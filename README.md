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

Aegle needs Agda 2.10. `cabal.project` pins a patched revision from a local
clone at `/home/piter/agda`; change `location` there for another machine. The
Stack configuration has not been updated. Build with Cabal and GHC 9.14.1.
If Cabal fails to re-fetch the submodules of its Agda checkout after a change
to `cabal.project`, remove `dist-newstyle/src` and build again.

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

`aegle index CONFIG` resumes by default. Libraries are processed one at a
time, after the libraries they depend on. Each library is first collected
(which definitions are transparent, and what each module imports) and then
translated. Both results are stored per module, so an interrupted run
continues where it stopped. `--fresh` discards the database content.

An unchanged module is recognised from its sources and is not loaded. A
module is processed again when one of these changes:

- its source, or the source of a module it imports, directly or indirectly;
- the name or `.agda-lib` file of a library of one of those modules;
- for translation, the transparent definitions visible in it. A library that
  re-exports a module of an earlier library under `transparent_defs: auto`
  can change these, so earlier modules are then translated again.

Libraries can be added anywhere in the list, and transparency settings, paths
and timeouts can change. A new Agda version processes every module again; only
a new index format needs a new index. A library can be removed only if it
never completed. If Agda loads a dependency from outside the configuration,
every module is processed again. A definition that exceeds
`--definition-timeout` stays opaque or missing until its module is processed
again.

#### Incomplete modules

A module that fails, exceeds `--module-timeout SECONDS` or exhausts the heap
is recorded and the run continues. Modules are processed after the modules of
their library that they import, and importers of a failed module are recorded
as blocked. Data from an earlier run is kept for such modules. Every run tries
them again, so a module that never finishes costs its timeout each time. Set
both a module timeout and a heap limit:

```sh
aegle index CONFIG --module-timeout 600 +RTS -M10G -RTS
```

`aegle status` lists incomplete modules with the reason.

#### Adding single files

```sh
aegle add src/Example.agda src/Other.agda
```

adds files that Agda has just checked, usually in 3 to 20 seconds. It reads their
interfaces, and also adds the modules they import that are not in the index. Everything
else stays as it is. A file that has no current interface is refused.

- The library is the one that contains the files. It replaces the library of the same
  name in `AGDA_DIR`, so any checkout can add to one index. `AGDA_DIR` must register the
  libraries it depends on.
- If a module differs between checkouts, the index has the version added last.
- Definitions are transparent as with `transparent_defs: auto`; `except` is not read.
- Processes that write to one database take turns. `tools/aegle-add-later FILE…` queues files
  for one background process and returns at once, for use after each successful check.

A later `aegle index` keeps the added modules whose sources and imports agree with its own,
and does not load them again.

#### Using existing interfaces

`aegle index --interface-only CONFIG` reads up-to-date `.agdai` files and never
type-checks, except for the Agda builtins. A module without a current interface
is recorded as `no-interface`. Interfaces must come from the Agda version that
Aegle is built with, which `.aegle-log/progress.log` names.

`aegle status` shows, per library, whether it completed and how many modules
are stored, and whether the final cleanup of the last run was confirmed. Run
only one indexer per database, and do not edit sources while it runs.

Every module is checked in a fresh Agda state. Decoded interfaces are reused
while the live heap stays below 3 GiB, or a quarter of the `-M` limit if
smaller.
A file whose declarations are only bare `import`s is not typechecked.

Old indexes without completion records remain searchable. The schema migration
cannot reconstruct fingerprints. Use another database for a new index or
explicitly select `aegle index --fresh CONFIG` to discard the existing rows.
An index with fingerprints from an earlier version of Aegle can be resumed
with the same or an extended configuration. Its modules are translated once
more.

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

### Search from the CLI

```sh
stack exec aegle -- search ': (A B : U) → (A → B) → A → B'
# For repeated queries:
stack exec aegle -- interactive
```

### Find a statement by its shape

`aegle find` takes a pattern in Agda source syntax, with operators and without
implicit arguments:

```sh
aegle find 'x ≤ y → y ≤ x → x ≡ y'
aegle find 'Prime p → p ∣ m * n → p ∣ m ⊎ p ∣ n'
aegle find '(m n : ℕ) → m + n ≡ n + m'
aegle find 'comm : _*_, ℤ' --library standard-library-2.4 --json
```

- `_` matches anything. Single letters (`x`, `A₁`), plurals (`xs`) and names bound
  by a quantifier are variables; a variable stands for the same term everywhere.
- A pattern with `→` describes the whole statement. Its premises match different
  hypotheses in any order, and the statement may have more. `⊢ P` matches a
  conclusion. Any other pattern may occur anywhere in the statement.
- Commas separate patterns that must all match. Names before a colon must occur
  in the name of the declaration.
- Definitions are unfolded where needed, so the first pattern finds
  `Antisymmetric _≡_ _≤_`. An equation also matches with its sides exchanged.

Results show the declaration as written, with the headers of the enclosing
modules, if `AGDA_DIR` registers the indexed libraries. The best matches come
first: those in the conclusion with the fewest additional hypotheses.

Limits: this is first-order matching, without currying or other isomorphisms;
use `search` for those. Fixities are not indexed, so `find` assumes those of the
standard library; add parentheses around other operators. Statements above 32 kB
are not searched.

### Compact search and declaration lookup

```sh
aegle lookup Data.Nat.Properties.+-comm --json
aegle lookup HN.ApproximateOrder.Scores.bound --library agda-tensor-geometry
aegle search ': (A B : U) → (A → B) → A → B' --json --limit 5
```

`lookup` matches the name of a declaration or re-export exactly; without a module
it finds the name in every module. If `AGDA_DIR` registers the library, it shows
the declaration as written and the headers of the enclosing modules. It returns the
canonical name and can read completed modules during indexing. Both commands
accept `--library` for the defining library and `--limit` for the number of
results. Type search applies these options after matching.

```sh
aegle deps Arithmetic.SmithValuation.abs-det --json
aegle uses Arithmetic.SmithDeterminant.diag --library agda-tensor-geometry
```

`deps` lists the constants that the statement of a declaration mentions. `uses`
lists the declarations whose statement mentions a constant; for a re-export or a
recorded module copy it searches for the original definition. Proofs are not
indexed, so neither command reports the dependencies of a proof.

A module application such as `module N = M A` copies the definitions of `M`.
Type search shows the copies of one definition that have the same type as one
result and lists the other names under `copies`. Copies at different types stay
separate. `--limit` counts these groups. Rows indexed by an earlier version have
no recorded origin and are not grouped until their module is indexed again.

`--json` returns one object with `results` and `truncated`, defaulting to ten
results. Each entry gives the library, qualified name, kind, Aegle's rendering
of the original signature, top-level source module and Agda's one-based
character offset within the indexed file. Generated modules may have different
offsets from their originals. An empty result has `results: []`. Query errors
go to stderr with a nonzero exit code.

### Imports and outlines

`aegle import` suggests where to import a name from. Without a name it reads Agda's
messages from the standard input. It ranks modules by how often the libraries in
`AGDA_DIR` import the name from them; the standard library is not counted.

```bash
aegle import +-comm --file src/Example.agda
agda src/Example.agda | aegle import
```

`aegle outline` lists the signatures of a module or a file, with line numbers. It
reads the source and needs no database.

```bash
aegle outline Data.Nat.Properties ⊔-comm
aegle outline src/Example.agda
```

`AEGLE_SOURCES` lists source directories, separated by colons, that can be newer than
the index. If `lookup` or `import` finds nothing in the index, it reads these and marks
the result `source scan, not indexed`. `outline` reads them first. For a module that
occurs in several directories, the first is used. `tools/aegle-local` sets the variable:
the checkout around the working directory comes first.

`lookup` finds unindexed names also by a part of their path, such as `Limit.bound`, and
`outline` accepts a module inside a file, such as `Example.Limit`.

### Lemmas that apply

`aegle apply` finds lemmas that prove a goal, and lists the premises that remain. Variables of the lemma stand for terms of the goal:

```sh
aegle apply --have 'x ≤ y' 'x * z ≤ y * z' --about ℕ
```

Without a goal, it lists what follows from the assumptions in one step:

```sh
aegle apply --have 'x ∣ y' --have 'x ∣ z' --about ℕ
```

`--about` restricts the search to statements that mention a name, such as a type. Types are not checked, so a result can fail to apply.

### Theories developed twice

`aegle analogues MODULE` lists modules that develop the same theory for other operations, for example `Arithmetic.IntegerDwork` for `Polynomial.Dwork`. Without a module it lists the best pairs. It compares rare names, and statements that differ by one renaming of constants.

The renaming also translates the other lemmas of a module. `perhaps also in M` lists those whose translation is not indexed. They are suggestions, and may be false.

### Laws by their form

`aegle laws` finds lemmas that are instances of the laws in a library of shapes. A shape is an Agda record: its parameters are operations and its fields are laws. The default library is `agda-refactor-shapes`. `tools/find-shapes` groups the results by operation, and shows which laws are proved, which are proved by a separate induction, and which are missing.

```sh
tools/find-shapes Polynomial.Multilinear
tools/find-shapes --by-hand
```

It reads statements only and proves nothing. A law stated in another form than in the library is missed.

`aegle shapes MODULE` names the laws that the lemmas of a module state, such as homomorphism, exchange or map composition, and lists the operations with several laws of a fold. Without a module it lists such operations in all libraries: they may be instances of one fold.

```sh
aegle shapes Algebra.RangeSum
aegle shapes --law "map composition"
```

It reads statements only and proves nothing. A law stated in an unusual form, or as a field of a record, is missed.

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
