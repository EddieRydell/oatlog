use crate::{
    codegen::{ident, serde_derive},
    lir::{Theory, TypeKind},
};
use proc_macro2::TokenStream;
use quote::{format_ident, quote};

pub(crate) struct ContainerCodegen {
    pub(crate) prim_wrappers: Vec<TokenStream>,
    pub(crate) struct_def: TokenStream,
    pub(crate) canonicalize_body: TokenStream,
    pub(crate) reset_body: TokenStream,
    pub(crate) api_methods: TokenStream,
}
pub(crate) fn codegen_containers(theory: &Theory) -> ContainerCodegen {
    use crate::lir::ContainerKind;
    use heck::ToSnakeCase as _;

    let serde_attr = serde_derive();
    let mut prim_wrappers = Vec::new();
    let mut struct_fields = Vec::new();
    let mut clear_stmts = Vec::new();
    let mut canonicalize_body = TokenStream::new();
    let mut reset_body = TokenStream::new();
    let mut api_methods = TokenStream::new();

    for spec in &theory.containers {
        let ty_data = &theory.types[spec.ty];
        let is_symbolic = matches!(ty_data.kind, TypeKind::Symbolic);
        let sort_ty = ident::type_ty(ty_data);
        let field = ident::type_uf(ty_data);
        let snake = ty_data.name.to_snake_case();
        let get_fn = format_ident!("get_{snake}");
        let intern_fn = format_ident!("intern_{snake}");

        clear_stmts.push(quote! { self.#field.clear(); });

        if !is_symbolic {
            prim_wrappers.push(quote! {
                eclass_wrapper_ty!(#serde_attr #sort_ty);
            });
        }

        let find_self_const = if is_symbolic {
            quote! { let id = self.uf.#field.find_const(id); }
        } else {
            quote! {}
        };

        match spec.kind {
            ContainerKind::Vec(elem_ty) => {
                let elem_data = &theory.types[elem_ty];
                let elem_rust = ident::type_ty(elem_data);
                let elem_is_sym = matches!(elem_data.kind, TypeKind::Symbolic);
                struct_fields.push(quote! {
                    pub #field: VecArena<#sort_ty, #elem_rust>,
                });

                if is_symbolic {
                    let elem_uf = ident::type_uf(elem_data);
                    canonicalize_body.extend(quote! {
                        progress |= self.containers.#field.canonicalize_sym(
                            &mut self.#field,
                            self.#elem_uf.num_uprooted(),
                            |x| self.#elem_uf.find(x),
                        );
                    });
                    reset_body.extend(quote! {
                        self.containers.#field.reset_uprooted();
                    });
                }

                let map_elem = if elem_is_sym {
                    let elem_uf = ident::type_uf(elem_data);
                    quote! { items.into_iter().map(|x| self.uf.#elem_uf.find(x)).collect() }
                } else {
                    quote! { items.into_iter().collect() }
                };
                let intern_call = if is_symbolic {
                    quote! { self.uf.containers.#field.intern_sym(&mut self.uf.#field, val) }
                } else {
                    quote! { self.uf.containers.#field.intern_prim(val) }
                };
                api_methods.extend(quote! {
                    #[must_use]
                    pub fn #get_fn(&self, id: #sort_ty) -> &[#elem_rust] {
                        #find_self_const
                        self.uf.containers.#field.get(id)
                    }
                    pub fn #intern_fn(&mut self, items: impl IntoIterator<Item = #elem_rust>) -> #sort_ty {
                        let val: Vec<#elem_rust> = #map_elem;
                        #intern_call
                    }
                });
            }
            ContainerKind::Set(elem_ty) => {
                let elem_data = &theory.types[elem_ty];
                let elem_rust = ident::type_ty(elem_data);
                let elem_is_sym = matches!(elem_data.kind, TypeKind::Symbolic);
                struct_fields.push(quote! {
                    pub #field: SetArena<#sort_ty, #elem_rust>,
                });

                if is_symbolic {
                    let elem_uf = ident::type_uf(elem_data);
                    canonicalize_body.extend(quote! {
                        progress |= self.containers.#field.canonicalize_sym(
                            &mut self.#field,
                            self.#elem_uf.num_uprooted(),
                            |x| self.#elem_uf.find(x),
                        );
                    });
                    reset_body.extend(quote! {
                        self.containers.#field.reset_uprooted();
                    });
                }

                let map_elem = if elem_is_sym {
                    let elem_uf = ident::type_uf(elem_data);
                    quote! { items.into_iter().map(|x| self.uf.#elem_uf.find(x)).collect() }
                } else {
                    quote! { items.into_iter().collect() }
                };
                let intern_call = if is_symbolic {
                    quote! { self.uf.containers.#field.intern_sym(&mut self.uf.#field, val) }
                } else {
                    quote! { self.uf.containers.#field.intern_prim(val) }
                };
                api_methods.extend(quote! {
                    #[must_use]
                    pub fn #get_fn(&self, id: #sort_ty) -> &std::collections::BTreeSet<#elem_rust> {
                        #find_self_const
                        self.uf.containers.#field.get(id)
                    }
                    pub fn #intern_fn(&mut self, items: impl IntoIterator<Item = #elem_rust>) -> #sort_ty {
                        let val: std::collections::BTreeSet<#elem_rust> = #map_elem;
                        #intern_call
                    }
                });
            }
            ContainerKind::Map(key_ty, val_ty) => {
                let key_data = &theory.types[key_ty];
                let val_data = &theory.types[val_ty];
                let key_rust = ident::type_ty(key_data);
                let val_rust = ident::type_ty(val_data);
                let key_is_sym = matches!(key_data.kind, TypeKind::Symbolic);
                let val_is_sym = matches!(val_data.kind, TypeKind::Symbolic);
                struct_fields.push(quote! {
                    pub #field: MapArena<#sort_ty, #key_rust, #val_rust>,
                });

                if is_symbolic {
                    let dep_uprooted = match (key_is_sym, val_is_sym) {
                        (true, true) if key_ty == val_ty => {
                            let kuf = ident::type_uf(key_data);
                            quote! { self.#kuf.num_uprooted() }
                        }
                        (true, true) => {
                            let kuf = ident::type_uf(key_data);
                            let vuf = ident::type_uf(val_data);
                            quote! { self.#kuf.num_uprooted() + self.#vuf.num_uprooted() }
                        }
                        (true, false) => {
                            let kuf = ident::type_uf(key_data);
                            quote! { self.#kuf.num_uprooted() }
                        }
                        (false, true) => {
                            let vuf = ident::type_uf(val_data);
                            quote! { self.#vuf.num_uprooted() }
                        }
                        (false, false) => quote! { 0 },
                    };
                    let canon_k = if key_is_sym {
                        let kuf = ident::type_uf(key_data);
                        quote! { MapCanonOut::Key(self.#kuf.find(k)) }
                    } else {
                        quote! { MapCanonOut::Key(k) }
                    };
                    let canon_v = if val_is_sym {
                        let vuf = ident::type_uf(val_data);
                        quote! { MapCanonOut::Val(self.#vuf.find(v)) }
                    } else {
                        quote! { MapCanonOut::Val(v) }
                    };
                    let merge_v = if val_is_sym {
                        let vuf = ident::type_uf(val_data);
                        quote! {
                            let r1 = self.#vuf.find(v1);
                            let r2 = self.#vuf.find(v2);
                            if r1 == r2 {
                                MapCanonOut::Merged(r1, false)
                            } else {
                                MapCanonOut::Merged(self.#vuf.union(r1, r2), true)
                            }
                        }
                    } else {
                        quote! { MapCanonOut::Merged(v2, false) }
                    };
                    canonicalize_body.extend(quote! {
                        progress |= self.containers.#field.canonicalize_sym(
                            &mut self.#field,
                            #dep_uprooted,
                            |op| match op {
                                MapCanonOp::CanonKey(k) => { #canon_k }
                                MapCanonOp::CanonVal(v) => { #canon_v }
                                MapCanonOp::MergeVal(v1, v2) => { #merge_v }
                            },
                        );
                    });
                    reset_body.extend(quote! {
                        self.containers.#field.reset_uprooted();
                    });
                }

                let map_k = if key_is_sym {
                    let kuf = ident::type_uf(key_data);
                    quote! { self.uf.#kuf.find(k) }
                } else {
                    quote! { k }
                };
                let map_v = if val_is_sym {
                    let vuf = ident::type_uf(val_data);
                    quote! { self.uf.#vuf.find(v) }
                } else {
                    quote! { v }
                };
                let intern_call = if is_symbolic {
                    quote! { self.uf.containers.#field.intern_sym(&mut self.uf.#field, val) }
                } else {
                    quote! { self.uf.containers.#field.intern_prim(val) }
                };
                api_methods.extend(quote! {
                    #[must_use]
                    pub fn #get_fn(&self, id: #sort_ty) -> &std::collections::BTreeMap<#key_rust, #val_rust> {
                        #find_self_const
                        self.uf.containers.#field.get(id)
                    }
                    pub fn #intern_fn(&mut self, items: impl IntoIterator<Item = (#key_rust, #val_rust)>) -> #sort_ty {
                        let val: std::collections::BTreeMap<#key_rust, #val_rust> = items
                            .into_iter()
                            .map(|(k, v)| (#map_k, #map_v))
                            .collect();
                        #intern_call
                    }
                });
            }
        }
    }

    let struct_def = quote! {
        #[allow(unreachable_pub, unnameable_types)]
        #[derive(Clone, Debug, Default)]
        #serde_attr
        pub struct Containers {
            #(#struct_fields)*
        }
        #[allow(unreachable_pub, dead_code)]
        impl Containers {
            fn clear(&mut self) {
                #(#clear_stmts)*
            }
        }
    };

    ContainerCodegen {
        prim_wrappers,
        struct_def,
        canonicalize_body,
        reset_body,
        api_methods,
    }
}
