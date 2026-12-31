use crate::{
    codegen::{MultiUnzipVec as _, ident, query},
    frontend::primitive::PrimReturnKind,
    ids::{GlobalId, TypeId},
    lir::{GlobalCompute, Initial, Literal, RelationKind, Theory},
    typed_vec::TVec,
};
use itertools::Itertools as _;
use proc_macro2::TokenStream;
use quote::{format_ident, quote};
use std::collections::BTreeMap;
pub(crate) fn codegen_schedule(
    theory: &Theory,
    schedule: &crate::lir::Schedule,
    receiver: &TokenStream,
    ctx_arg_sole: &TokenStream,
) -> TokenStream {
    match schedule {
        crate::lir::Schedule::Run { ruleset, until } => {
            let step_fn = match ruleset {
                None => format_ident!("step"),
                Some(name) => ident::ruleset_step(name),
            };
            match until {
                None => quote! { #receiver.#step_fn(#ctx_arg_sole) },
                Some(check_id) => {
                    let check_fn = ident::check_fn(*check_id);
                    quote! {
                        if #receiver.#check_fn(#ctx_arg_sole) {
                            false
                        } else {
                            #receiver.#step_fn(#ctx_arg_sole)
                        }
                    }
                }
            }
        }
        crate::lir::Schedule::Repeat(count, inner) => {
            let inner_code = codegen_schedule(theory, inner, receiver, ctx_arg_sole);
            quote! {
                {
                    let mut __changed = false;
                    for _ in 0..#count {
                        if !{ #inner_code } {
                            break;
                        }
                        __changed = true;
                    }
                    __changed
                }
            }
        }
        crate::lir::Schedule::Saturate(inner) => {
            let inner_code = codegen_schedule(theory, inner, receiver, ctx_arg_sole);
            quote! {
                {
                    let mut __changed = false;
                    while { #inner_code } {
                        __changed = true;
                    }
                    __changed
                }
            }
        }
        crate::lir::Schedule::Seq(items) => {
            let parts = items
                .iter()
                .map(|s| codegen_schedule(theory, s, receiver, ctx_arg_sole));
            quote! {
                {
                    let mut __changed = false;
                    #(__changed |= { #parts };)*
                    __changed
                }
            }
        }
        crate::lir::Schedule::Clear(rels) => {
            use heck::ToSnakeCase as _;
            let clears = rels.iter().filter_map(|&name| {
                let rel = theory
                    .relations
                    .iter()
                    .flatten()
                    .find(|r| r.name == name && matches!(r.kind, RelationKind::Table { .. }))?;
                let release_fn = format_ident!("release_{}", rel.name.to_snake_case());
                Some(quote! {
                    #receiver.#release_fn();
                })
            });
            quote! {
                {
                    #(#clears)*
                    false
                }
            }
        }
    }
}

pub(crate) fn codegen_globals_and_initial(
    theory: &Theory,
    ctx_arg_sole: &TokenStream,
) -> (Vec<TokenStream>, TVec<GlobalId, usize>, Vec<TokenStream>) {
    fn global_compute_to_expr(
        theory: &Theory,
        global_id: GlobalId,
        compute: &GlobalCompute,
        assigned_indices: &TVec<GlobalId, usize>,
    ) -> TokenStream {
        match compute {
            GlobalCompute::Literal(Literal::F64(crate::frontend::sexp::OrdF64(x))) => {
                quote! { OrdF64(#x) }
            }
            GlobalCompute::Literal(Literal::Bool(x)) => {
                quote! { #x }
            }
            GlobalCompute::Literal(Literal::I64(x)) => {
                quote! { #x }
            }
            GlobalCompute::Literal(Literal::String(x)) => {
                let x = x.0;
                quote! { IString ( #x ) }
            }
            GlobalCompute::Compute { relation, args } => {
                let relation_ = &theory.relations[relation]
                    .as_ref()
                    .expect("only LIR relations (the `Some` case) can be used in `Compute`");
                match &relation_.kind {
                    RelationKind::Global { .. } | RelationKind::SubstBest { .. } => panic!(),
                    RelationKind::ExternConst { .. } => {
                        let const_ident = ident::extern_const(relation_);
                        quote! { #const_ident }
                    }
                    RelationKind::Table { .. } => {
                        let (row, compute_row) = args
                            .iter()
                            .enumerate()
                            .map(|(i, id)| {
                                let ty = theory.global_variable_types[id];
                                let ty_ = &theory.types[ty];
                                let tmp = format_ident!("tmp{i}");
                                let idx = assigned_indices[id];
                                let field = ident::type_global(ty_);
                                (
                                    tmp.clone(),
                                    quote! {
                                        let #tmp = theory.#field.get(#idx);
                                    },
                                )
                            })
                            .collect_vecs();

                        let (last, last_compute) = {
                            let ty = theory.global_variable_types[global_id];
                            let ty_ = &theory.types[ty];
                            if ty_.is_zero_sized() {
                                (vec![], quote! {})
                            } else if ty_.is_slotted() {
                                let tmp = format_ident!("tmp_res");
                                let make_fn = ident::rel_make(relation_);
                                return quote! {
                                    {
                                        #(#compute_row)*
                                        let #tmp = theory.#make_fn(#(#row),*);
                                        #tmp
                                    }
                                };
                            } else {
                                let tmp = format_ident!("tmp_res");
                                let uf = ident::type_uf(ty_);
                                (
                                    vec![quote! { #tmp }],
                                    quote! {
                                        let #tmp = theory.uf.#uf.add_eclass();
                                    },
                                )
                            }
                        };

                        let insert_ident = ident::delta_insert_row(relation_);

                        quote! {
                            {
                                #(#compute_row)*
                                #last_compute
                                theory.delta.#insert_ident((#(#row,)* #(#last,)*));
                                #(#last)*
                            }
                        }
                    }
                    RelationKind::Primitive {
                        codegen: _,
                        out_col: _,
                        takes_uf,
                        ctx_kind,
                        return_kind,
                    } => {
                        let (row, compute_row): (Vec<_>, Vec<_>) = args
                            .iter()
                            .enumerate()
                            .map(|(i, arg)| {
                                let idx = assigned_indices[*arg];
                                let ty = theory.global_variable_types[*arg];
                                let ty_ = &theory.types[ty];
                                let field = ident::type_global(ty_);
                                let tmp = format_ident!("tmp_{i}");
                                (
                                    quote!(#tmp),
                                    quote! {
                                        let #tmp = theory.#field.get(#idx);
                                    },
                                )
                            })
                            .collect_vecs();
                        let rel = ident::rel_get(relation_);
                        let uf_arg = takes_uf.then(|| quote!(&mut theory.uf));
                        let call = query::prim_call_expr(&rel, uf_arg, *ctx_kind, &row);
                        let extract = match return_kind {
                            PrimReturnKind::Iter => quote! { #call.next().unwrap().0 },
                            PrimReturnKind::OptionVal => quote! { #call.unwrap() },
                            PrimReturnKind::DirectVal => quote! { #call },
                            PrimReturnKind::TupleVal => quote! { #call.0 },
                            PrimReturnKind::BoolPred => {
                                panic!("predicate cannot initialize global")
                            }
                        };
                        quote! {
                            {
                                #(#compute_row)*
                                #extract
                            }
                        }
                    }
                }
            }
        }
    }

    let mut map: BTreeMap<TypeId, usize> = BTreeMap::new();
    let mut assigned_indices: TVec<GlobalId, usize> = TVec::new();

    let mut uncanonicalized_globals = false;
    let canonicalization = |uncanonicalized_globals: &mut bool| {
        if *uncanonicalized_globals {
            *uncanonicalized_globals = false;
            quote! {
                theory.canonicalize(#ctx_arg_sole);
            }
        } else {
            quote! {}
        }
    };

    let read_global = |arg: GlobalId, assigned_indices: &TVec<GlobalId, usize>| -> TokenStream {
        let idx = assigned_indices[arg];
        let ty = theory.global_variable_types[arg];
        let ty_ = &theory.types[ty];
        let field = ident::type_global(ty_);
        quote! { theory.#field.get(#idx) }
    };

    let mut theory_initial: Vec<TokenStream> = theory
        .initial
        .iter()
        .map(|initial| match initial {
            Initial::Run { ruleset, steps } => {
                let steps = steps.get();
                let canonicalize = canonicalization(&mut uncanonicalized_globals);
                let step_fn = match ruleset {
                    None => format_ident!("step"),
                    Some(name) => ident::ruleset_step(name),
                };
                quote! {
                    #canonicalize
                    for _ in 0..#steps { theory.#step_fn(#ctx_arg_sole); }
                }
            }
            Initial::RunSchedule(schedule) => {
                let canonicalize = canonicalization(&mut uncanonicalized_globals);
                let code = codegen_schedule(theory, schedule, &quote!(theory), ctx_arg_sole);
                quote! {
                    #canonicalize
                    let _ = { #code };
                }
            }
            Initial::ComputeGlobal { global_id, compute } => {
                let ty = theory.global_variable_types[global_id];
                let ty_data = &theory.types[ty];

                let expr = global_compute_to_expr(theory, *global_id, compute, &assigned_indices);
                let idx = {
                    let entry = map.entry(ty).or_default();
                    let idx = *entry;
                    *entry += 1;
                    idx
                };

                uncanonicalized_globals = true;
                assigned_indices.push_expected(*global_id, idx);
                if ty_data.is_zero_sized() {
                    quote! {
                        let _ = #expr;
                    }
                } else {
                    let field = ident::type_global(ty_data);
                    quote! {
                        {
                            let __global_val = #expr;
                            theory.#field.define(#idx, __global_val);
                        }
                    }
                }
            }
            Initial::Union(lhs, rhs) => {
                let canonicalize = canonicalization(&mut uncanonicalized_globals);
                let ty = theory.global_variable_types[*lhs];
                let ty_data = &theory.types[ty];
                let union_explicit_fn = ident::type_union_explicit(ty_data);
                let lhs_expr = read_global(*lhs, &assigned_indices);
                let rhs_expr = read_global(*rhs, &assigned_indices);
                uncanonicalized_globals = true;
                quote! {
                    #canonicalize
                    {
                        let __a = #lhs_expr;
                        let __b = #rhs_expr;
                        let _ = theory.uf.#union_explicit_fn(__a, __b, "toplevel union");
                    }
                }
            }
            Initial::Set { relation, args } => {
                let canonicalize = canonicalization(&mut uncanonicalized_globals);
                let rel = theory.relations[*relation].as_ref().unwrap();
                let insert_ident = ident::delta_insert_row(rel);
                let vals: Vec<_> = args
                    .iter()
                    .map(|&g| read_global(g, &assigned_indices))
                    .collect();
                uncanonicalized_globals = true;
                quote! {
                    #canonicalize
                    theory.delta.#insert_ident((#(#vals,)*));
                }
            }
            Initial::Subsume { relation, args } => {
                let canonicalize = canonicalization(&mut uncanonicalized_globals);
                let rel = theory.relations[*relation].as_ref().unwrap();
                let subsume_ident = ident::delta_subsume_row(rel);
                let vals: Vec<_> = args
                    .iter()
                    .map(|&g| read_global(g, &assigned_indices))
                    .collect();
                uncanonicalized_globals = true;
                quote! {
                    #canonicalize
                    theory.delta.#subsume_ident((#(#vals,)*));
                }
            }
            Initial::Delete { relation, args } => {
                let canonicalize = canonicalization(&mut uncanonicalized_globals);
                let rel = theory.relations[*relation].as_ref().unwrap();
                let delete_ident = ident::delta_delete_row(rel);
                let vals: Vec<_> = args
                    .iter()
                    .map(|&g| read_global(g, &assigned_indices))
                    .collect();
                uncanonicalized_globals = true;
                quote! {
                    #canonicalize
                    theory.delta.#delete_ident((#(#vals,)*));
                }
            }
            Initial::Check {
                check_id,
                expect_fail,
                src,
            } => {
                let canonicalize = canonicalization(&mut uncanonicalized_globals);
                let check_fn = ident::check_fn(*check_id);
                if *expect_fail {
                    quote! {
                        #canonicalize
                        assert!(!theory.#check_fn(#ctx_arg_sole), "expected check to fail: {}", #src);
                    }
                } else {
                    quote! {
                        #canonicalize
                        assert!(theory.#check_fn(#ctx_arg_sole), "check failed: {}", #src);
                    }
                }
            }
            Initial::Push(count) => {
                let canonicalize = canonicalization(&mut uncanonicalized_globals);
                quote! {
                    #canonicalize
                    for _ in 0..#count { theory.push(); }
                }
            }
            Initial::Pop(count) => {
                let canonicalize = canonicalization(&mut uncanonicalized_globals);
                quote! {
                    #canonicalize
                    for _ in 0..#count {
                        assert!(theory.pop(), "pop on empty snapshot stack");
                    }
                }
            }
            Initial::Panic(msg) => {
                quote! {
                    panic!("explicit panic: {}", #msg);
                }
            }
        })
        .collect();
    theory_initial.push(canonicalization(&mut uncanonicalized_globals));

    let global_variable_fields = map
        .keys()
        .filter_map(|ty| {
            let ty_data = &theory.types[ty];
            if ty_data.is_zero_sized() {
                None
            } else {
                let field = ident::type_global(ty_data);
                let typ = ident::type_ty(ty_data);
                Some(quote! { #field : GlobalVars<#typ>, })
            }
        })
        .collect_vec();

    (global_variable_fields, assigned_indices, theory_initial)
}

