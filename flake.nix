{
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-26.11";
  outputs = { self, nixpkgs }:
    let
      system = "x86_64-linux";
      pkgs = import nixpkgs { inherit system; };
      julia = (pkgs.callPackage (import "${nixpkgs}/pkgs/development/compilers/julia/generic-bin.nix" {
        version = "1.14.0-rc1";
        sha256.x86_64-linux = "sha256-OBwiToqjrlfrGb1gz0fhiHqs9NG59a6SclWRaxumQl0=";
      }) { }).overrideAttrs { doInstallCheck = false; };
    in
    {
      devShell.${system} = pkgs.stdenv.mkDerivation rec {
        name = "lean-kernel-arena";
        buildInputs = with pkgs; [
          (python3.withPackages (p : with p; [ jinja2 pyyaml jsonschema markdown ]))
          elan
          rustc
          cargo
          # llvm-profdata for PGO builds must match the LLVM version of rustc
          rustc.llvmPackages.libllvm
          perf
          libffi
          libffi.dev
          pkg-config
          cmake
          jq
          just
          pypy
          monolith
          nodejs
          binaryen
          ocaml
          opam
          autoconf
          rsync
          which
          gmp
          zig
          ghc
          texlive.combined.scheme-basic
          dotnet-sdk_10
          jdk
          julia
        ];
      };
    };
}
