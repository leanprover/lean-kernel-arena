{
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-26.11";
  outputs = { self, nixpkgs }:
    let
      system = "x86_64-linux";
      pkgs = import nixpkgs { inherit system; };
      julia = (pkgs.callPackage (import "${nixpkgs}/pkgs/development/compilers/julia/generic-bin.nix" {
        version = "1.14.0-beta2";
        sha256.x86_64-linux = "sha256-b5LCluH1V0X9qtuvWTIGrj05z5hoQ6cVOjFEmCV/zEo=";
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
