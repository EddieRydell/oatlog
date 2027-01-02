{
  inputs = {
    systems.url = "github:nix-systems/default";
    flake-utils = {
      url = "github:numtide/flake-utils";
      inputs.systems.follows = "systems";
    };
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    rust-overlay = {
      url = "github:oxalica/rust-overlay";
      inputs.nixpkgs.follows = "nixpkgs";
    };
  };

  outputs = inputs:
    inputs.flake-utils.lib.eachDefaultSystem (system:
      let
        pkgs = import inputs.nixpkgs {
          inherit system;
          overlays = [ inputs.rust-overlay.overlays.default ];
        };

        rust-stable = pkgs.rust-bin.stable.latest.default.override {
          extensions = [ "clippy" "rust-analyzer" "rust-src" "rustfmt" ];
        };
      in {
        formatter = pkgs.writeShellApplication {
          name = "format";
          runtimeInputs = [ rust-stable pkgs.nixfmt-classic ];
          text = ''
            set -v
            cargo fmt --all
            find . -name '*.nix' -exec nixfmt {} +
          '';
        };

        devShells.default = pkgs.mkShell {
          nativeBuildInputs = [
            pkgs.bashInteractive
            pkgs.cargo-flamegraph
            pkgs.cargo-show-asm
            rust-stable
          ];

          shellHook = ''
            if git rev-parse --is-inside-work-tree > /dev/null 2>&1 && [ -n "''${CARGO_TARGET_DIR_PREFIX:-}" ]; then
              export CARGO_TARGET_DIR="$CARGO_TARGET_DIR_PREFIX$(git rev-parse --show-toplevel)"
            fi
          '';
        };

        apps.ci-cargo = {
          type = "app";
          program = "${pkgs.writeShellScript "ci-cargo" ''
            set -v -e
            PATH="${rust-stable}/bin:$PATH"
            cargo "$@"
          ''}";
        };
      });
}
