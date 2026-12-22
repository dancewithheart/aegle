# Aegle 🦅

A prototype type-based library search tool for Agda.

![Search using Aegle](./assets/aegle.gif)

## What It Does

Aegle searches Agda definitions library-wide by type, beyond syntactic equality:

- Match up to selected type isomorphisms, so we can find definitions whose types are essentially the same as the query but written in a different shape.

   <details>
     <summary>Supported type isomorphisms</summary>

  ```math
  \begin{align*}
  \Pi x : A. (\Pi y : B. C) &\cong \Pi y : B. (\Pi x : A. C) & \text{if } x \notin \mathrm{FV}(B) \land y \notin \mathrm{FV}(A) && (\Pi\text{-swap}) \\
  A \times B &\cong B \times A &&& (\Sigma\text{-swap}) \\
  \Sigma x : (\Sigma y : A. B). C &\cong \Sigma x: A. (\Sigma y: B[y\mapsto x]. C[x\mapsto (x, y)]) &&& (\Sigma\text{-assoc}) \\
  \Pi x : (\Sigma y : A. B). C &\cong \Pi x: A. (\Pi y: B[y\mapsto x]. C[x\mapsto (x, y)]) &&& (\text{curry}) \\
  \end{align*}
  ```

   </details>

- Match up to generalisation, so we can find definitions that fit the query type after an appropriate instantiation.

- Expand type aliases, so queries do not have to use the same aliases as the definitions they match.

- Resolve an unqualified name to all matching qualified names, allowing ambiguous names in queries.

Aegle also synthesises code that makes a matched definition fit the query type.

For query type `(A B : U) → (A → B) → A → B`, Aegle can suggest:

```agda
Function.Base._|>_ : (A : Set) (B : A → Set) (x : A) → ((x : A) → B x) → B x
```

with synthesised code:

```agda
(λ A B x y. _|>_ A (λ z. B) y x) : (A B : Set) → (A → B) → A → B
```

## Usage

### Preparation

1. Start PostgreSQL and keep it running while using Aegle.

   ```sh
   nix run .#service
   ```

2. Set the connection settings in another shell.

   ```sh
   export DATABASE_URL="postgresql://$USER@127.0.0.1:5432/aegle"
   ```

   For the web server:

   ```sh
   export PORT=8080
   ```

3. Generate Agda HTML. Aegle serves HTML files but does not generate them.
   For the bundled agda-stdlib:

   ```sh
   cd vendor/agda-stdlib
   make Everything.agda
   cd doc
   agda --html Everything.agda
   cd ../../..
   ```

### Build

```sh
stack build
```

Alternatively, build with Cabal, GHC 9.14.1 and Agda 2.9.0 (see `cabal.project`):

```sh
cabal build exe:aegle
cabal test all
```

Before running an uninstalled Cabal build, point the data-file lookup at the
source tree:

```sh
export aegle_postgres_datadir=$PWD/aegle-postgres aegle_app_datadir=$PWD/aegle-app
cabal run aegle -- index aegle_config.yaml
```

Nix builds are not supported yet.

### Index libraries

Run `aegle check-config CONFIG` to validate library dependencies and detect
duplicate module names without connecting to PostgreSQL or checking proofs.
Indexing runs the same check before changing the database.

```sh
stack exec aegle -- index aegle_config.yaml
```

Progress is written to `.aegle-log/progress.log` (follow it with `tail -f`).
Every 30 seconds (`--heartbeat SECONDS`, 0 disables) Aegle also reports the
module in progress, throughput, resident memory and GHC heap statistics.
To stop with a heap-overflow error instead of exhausting system memory, limit
the heap, e.g. `aegle index aegle_config.yaml +RTS -M16g -RTS`.

Run `aegle status` to inspect the connected database without applying migrations.
It reports declaration counts by library, total exports, and available module
fingerprints. These counts cannot establish coverage of unvisited source files.

`aegle index CONFIG` resumes by default. Each completed module is stored with
a fingerprint of its Agda interface, including transitive imports. A file whose
declarations are only bare `import`s is stored empty and is not typechecked:
typechecking it would load every imported module into the current state.
`open import` is still typechecked, because it can re-export names. Append new
libraries at the end of the list. Keep existing paths, order, transparency
settings, definition timeout, Agda version and index format unchanged.
`--resume` remains accepted. A successful pass removes obsolete modules.
Run only one indexer per database.

Old indexes without completion records remain searchable. The schema migration
cannot reconstruct fingerprints. Use another database for a new index or
explicitly select `aegle index --fresh CONFIG` to discard the existing rows.

The PostgreSQL integration tests run only if `AEGLE_TEST_DATABASE_URL` is set;
they overwrite that database.

### Local mathematics libraries

Run from the Aegle repository in the research workspace. The generator reads
the local stdlib (`$AGDA_STDLIB`, default `~/agda-stdlib`), the committed
`develop` revision of the sibling `agda-tensor-geometry` repository and the
current sources of the other sibling libraries. It requires Bash, Git, tar
and runghc.

```sh
tools/prepare-local-index
export AGDA_DIR="$PWD/generated/local/agda"
export aegle_postgres_datadir="$PWD/aegle-postgres" aegle_app_datadir="$PWD/aegle-app"
cabal run aegle -- check-config generated/local/index.yaml
```

With a database connection configured, run `aegle status` first. For an empty
database, start with `aegle index generated/local/stdlib.yaml`, then use
`aegle index generated/local/index.yaml` for subsequent runs. Regenerate
the inputs after changes to ATG, agda-math or the set of shared module names.
Keep the same timeout across runs.

The temporary collection agda-math can use the specialist libraries.
They must remain independent of it. When a module occurs in both, the
specialist library keeps its import name. Only the generated agda-math
copy and its clients use the `Math.` prefix. For example, look up
`Math.Algebra.AbelSummation` in `generated/local/agda-math/sources.tsv`
to find the original file. Use the original names in source code.
The rewrite targets ordinary qualified Agda names in these source trees.
It is lexical and does not resolve aliases or parse arbitrary Agda syntax.
Configuration checks validate module paths and dependencies. Agda checks
the rewritten definitions during indexing.

### Local indexing checkpoint (21 December 2026)

The local database is `aegle_math24`. The stdlib stage finished. The last
confirmed full-configuration run reached collection of module 130 of 397
in agda-linear-algebra. Collection precedes translation, so this counter
does not measure searchable declarations. Full indexing remains unverified.

Agda 2.9.0 exhausted its heap on computed witnesses. The fixes through
`agda-linear-algebra` commit `88adf82` replace expensive pattern matching
with projections and direct eliminators in the golden integer, Smith and
truncated series proofs. The later failure at module 91 occurred while
checking the import-only `Everything.agda`. Both Freyd modules named in
the terminal checked separately. The latest run skipped that aggregate
in 0.006 s and passed both modules. Restoring Agda state per file trades
memory for repeated dependency loading. Before changing that policy,
compare elapsed time and peak memory on the same prefix of the same pass.

To resume from this checkout, keep the generated inputs and the original
timeout. Check the database and log first. Run the final command only if
the previous indexer has stopped and the stored settings match.

```bash
export DATABASE_URL="postgresql:///aegle_math24?host=/var/run/postgresql"
export AGDA_DIR="$PWD/generated/local/agda"
export aegle_postgres_datadir="$PWD/aegle-postgres" aegle_app_datadir="$PWD/aegle-app"
AEGLE=$(cabal list-bin exe:aegle)
"$AEGLE" status
tail -n 3 .aegle-log/progress.log
"$AEGLE" index generated/local/index.yaml --definition-timeout 10 +RTS -N1 -A8m -M8g -RTS
```

### Search from the CLI

```sh
stack exec aegle -- search ': (A B : U) → (A → B) → A → B'
# For repeated queries:
stack exec aegle -- interactive
```

### Compact search and declaration lookup

```sh
aegle lookup Data.Nat.Properties.+-comm --json
aegle lookup HN.ApproximateOrder.Scores.bound --library agda-tensor-geometry
aegle search ': (A B : U) → (A → B) → A → B' --json --limit 5
```

`lookup` matches a qualified declaration or re-export exactly. It returns the
canonical name and can read completed modules during indexing. Both commands
accept `--library` for the defining library and `--limit` for the number of
results. Type search applies these options after matching.

`--json` returns one object with `results` and `truncated`, defaulting to ten
results. Each entry gives the library, qualified name, kind, Aegle's rendering
of the original signature, top-level source module and Agda's one-based
character offset within the indexed file. Generated modules may have different
offsets from their originals. An empty result has `results: []`. Query errors
go to stderr with a nonzero exit code.

### Serve the web UI

Serve the web UI with the generated HTML:

```sh
stack exec aegle -- serve --html-dir vendor/agda-stdlib/doc/html
```

Then open <http://localhost:8080> in your browser.

## Query Syntax

Queries have the form `[NAME ...] : TYPE`. A result must match `TYPE` and have
an unqualified identifier containing every `NAME` as a case-sensitive substring.

Query types use a restricted Agda-like syntax:

- Write all arguments explicitly; implicit arguments are not supported.
- Use prefix names instead of operators.
- Give a domain type for every pi binder.

Examples: `: (A B : U) → (A → B) → A → B` and `+ comm : Commutative Nat (_≡_ Nat) _+_`.

## Reference

Aegle grew out of this paper, though the implementation has since evolved:

- [Satoshi Takimoto et al., "Unification Modulo Isomorphisms between Dependent Types for Type-Based Library Search", TyDe 2025](https://dl.acm.org/doi/10.1145/3759538.3759651)

## TODO

- [ ] Make the search procedure complete for the intended search space
- [ ] Integration to agda-mode
- [ ] Operator parsing
- [ ] Implicit arguments
- [ ] Standalone database backend (Aegle currently relies on PostgreSQL)

## Acknowledgements

- Aegle's core calculus is based in part on [elaboration-zoo](https://github.com/AndrasKovacs/elaboration-zoo).
- The translation logic from Agda terms to Aegle terms is based on [agda2hs](https://github.com/agda/agda2hs).

## License

BSD-3-Clause. See [LICENSE](LICENSE).
