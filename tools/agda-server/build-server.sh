#!/bin/sh
# Compile the server against the library of revision 281cb2a545 built for Aegle.
cd "$(dirname "$0")" && nice ghc-9.14.1 -O1 -threaded -rtsopts \
  -XBlockArguments -XImportQualifiedPost \
  -package-db ~/.cabal/store/ghc-9.14.1-c6c3/package.db \
  -package-id Agda-2.10.0-168651ea1f44ced94e4b5b3bde99e3c05af0e501b04b879dc3a247242ff9f96d \
  -package mtl -package unix -package directory -outputdir os -o "${1:-agda-server}" Server.hs
