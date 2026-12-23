# Changelog for `aegle`

All notable changes to this project will be documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.0.0/),
and this project adheres to the
[Haskell Package Versioning Policy](https://pvp.haskell.org/).

## Unreleased

- `aegle find` searches statements by a pattern in Agda source syntax.
- `aegle lookup` accepts names without a module and shows declarations as written.
- `aegle import` suggests imports for names that are not in scope. It can read them
  from Agda's messages.
- `aegle outline` lists the declarations of a module or file with their signatures.
- Copies that a module exposes under new names, such as `Data.Nat.Properties.⊔-comm`,
  are indexed under these names. Existing indexes must be rebuilt to contain them.
- Statements keep the names of functions such as `Tensor.Legwise.kron`, defined in a
  module over a record. Before, such functions were replaced by their definitions.
- `aegle find` lists declarations of `…Example` modules last.
- If nothing matches, `aegle find` shows the closest statements that mention the same
  names, the statements that are too large to compare, and the libraries searched.
- If no declaration has the given name, `aegle lookup` lists names that contain it, or
  similar names.
- Patterns accept `∃ i, P` for `∃ λ i → P`.
- Fields of known records are replaced by their values if these are definitions.
  For example, `Data.Integer.Properties.i⊓j≤i` is stored as `i ⊓ j ≤ i`.
- `aegle search` writes candidate timings to `~/.local/state/aegle/search` instead of
  `.aegle-log` in the current directory.

## 0.1.0.0 - YYYY-MM-DD
