# Making Agda faster for several AI agents at once

Measurements and lessons, 2 to 24 December 2026.

## Problem

Several AI agents develop constructive mathematics in Agda on one computer
(12 cores, 37 GB of memory). The main library, agda-tensor-geometry (ATG below),
has about 1,650 modules. An agent writes a proof, asks Agda to check it, reads the
error and tries again. Three things slowed this loop:

1. **Checks that gave no answer.** They ran out of memory or time.
2. **Waiting.** Long checks held the memory that short ones needed.
3. **Searching.** Agents could not find lemmas that already existed.

In the 24 hours to midday on 24 December, Agda ran for 18 hours. Of these,
10.4 hours ended without a result, meaning neither "correct" nor an error message.
Agents also waited 15.6 hours in total.

We expected Agda's start-up time to be the main cost. It was not: checks of at most
15 s took 1.5 of the 18 hours.

## Results at a glance

| Change | Before | After | Evidence | In use |
|---|---|---|---|---|
| Rewriting 18 slow modules | 10 s to out of memory | 3 to 11 s | each module timed | yes |
| Stopping checks early, reserving memory from past use | 70% of run time without a result | 56% | check log, uncontrolled | yes |
| Waiting for a check, 90th percentile | 234 s | 0 s | check log, uncontrolled | yes |
| Larger allocation area (`-A256M`) | 2.9 to 4.4 s | 2.4 to 3.3 s | best of three, 3 modules | yes |
| Comparing copies of a definition without unfolding | out of memory at 4 GB, 69 s | 0.05 s, 67 MB | one regression test | yes, local compiler |
| Aegle: large number literals | 31.2 GB, unfinished | 0.2 s | test with 2 definitions | yes |
| Aegle: resuming a complete index | 177 s | 42 s | 1,366 modules, one run | yes |
| One loaded Agda shared by six checks | 29.4 s, 7.7 GB | 28.4 s + 7 s loading, 2.4 GB | six modules | no, experiment |
| Proof search on unseen lemmas | 24 of 60 (Agda's Auto) | 32 of 60 | 60 sampled lemmas | trial |
| Index from constants to statements | 864 to 881 ms | 1 to 2 ms | SQL step only | no, experiment |

"Uncontrolled" means that the two periods contained different work.

## 1. Slow proofs

The largest gains came from changing proofs, not tools. Examples:

| Module | Before | After |
|---|---|---|
| `Arithmetic.HullPolygon` | out of memory (6 GB) after 233 s | 3.8 s, 1.0 GB |
| `Arithmetic.ClipChain` | 581.6 s, 6.1 GB | 5.3 s, 1.3 GB |
| `Arithmetic.ClipPolygonCut` | 124.1 s, 5.6 GB | 4.3 s, 1.0 GB |
| `HN.Variational` | 60.6 s, 8.1 GB | 5.2 s, 0.8 GB |

ATG commits: `b54c947`, `ddea2de`, `84d6824`, `7c47bad`, `1e79449`, `7a8dec0`,
`65028ed`, `0d5d415`, `f33974c`, `142638b`. Two of the 18 modules, `HullBetween` and
`WidthMask`, also contained errors, which Agda could report only once memory sufficed.

The common cause is that Agda evaluates a large term it does not need to evaluate.
These changes helped:

- Prove the lemma for variables first, then apply it to the large term.
- Use a helper function with an explicit type instead of `with`. Agda normalises
  the goal before abstracting over a `with` expression.
- Give arguments explicitly where Agda would have to evaluate a term to infer them.
- Keep instantiated helper modules `private`. In one reduced example this cut the
  total from 68.4 s to 29.7 s, while typing time stayed near 15.6 s.
- Put a large type behind an `opaque` definition. `Arithmetic.A6toA10` went from
  unfinished at 6 GB to 4.9 s.

## 2. Running checks

All checks go through one script, `scripts/agda-check.sh` in ATG. It limits memory
and logs the waiting time, run time, peak memory and result of each check.

| Change | Commit |
|---|---|
| Limited number of concurrent checks, with a log | `24f1548` |
| Four slots, admitted by free memory | `cf7ddc8` |
| `-A256M`, which reduces garbage collection while loading | `dbdc7a0` |
| Import suggestions after a "not in scope" error | `40f1507` |
| A waiting check holds no slot | `42b39ad` |
| Memory reserved from past use, `--warm` copies interfaces | `dd13363`, `d5cc33a` (branch `perf/check-memory`) |
| A module is stopped after 60 s | `271ce5c`, `25c8a18` (branch `perf/fail-fast`) |

The last two rows went into use on 24 December at about 12:50:

| | 06:00–12:44 | 12:53–13:36 |
|---|---|---|
| Checks | 352 (52 per hour) | 162 (231 per hour) |
| Passed checks | 174 (26 per hour) | 78 (111 per hour) |
| Different files passed | 82 | 48 |
| Total waiting | 543 min | 2 min |
| Waiting, 90th percentile | 234 s | 0 s |
| Total run time | 380 min | 53 min |
| Run time without a result | 265 min (70%) | 29 min (56%) |
| Out of memory | 29 (8%) | 8 (5%) |
| Stopped by a time limit | 9 | 10 |

**Do not read the hourly rates as a speed-up factor.** The second period is only
43 minutes long, had more agents, and covered different modules. It does show that
waiting nearly disappeared. More than half of the run time still gave no result.

Other findings:

- Reserving 1.2 times the last peak plus 0.5 GB was too little for about 3% of 1,054
  past checks. It reserves 2.3 GB on average, instead of at least 3.5 GB.
- `--warm` copied 1,773 interface files in 1 s. The first check then took 4.8 s.
- In a sweep of 1,649 modules, 68% of the time went into loading interfaces.

## 3. The Agda compiler

We use a local build of Agda 2.10.0, commit `281cb2a545`, branch
`bounded-copy-compat-f51`. It combines two changes to how Agda compares terms:

- **Copies of definitions.** Applying a parameterised module creates copies of its
  definitions. The patch compares a copy with its original without unfolding either
  one. The regression test for Agda issue #8994 needs 0.05 s and 67 MB. Unpatched
  Agda ran out of memory at 4 GB after 69 s. An ordinary module,
  `Data.List.Properties`, showed no difference: 39.1 s and 39.7 s. Later branch:
  `syn-eq-module-copy-v2` (`76998c6ab1`), pull request #8995.
- **Arguments first.** For two applications of the same function, Agda first compares
  the arguments within a fixed budget, and only then unfolds the function.
  Later branch: `bounded-congruence-v2` (`56205475ba`), pull request #8993. We have
  no controlled measurement of this change on a whole library.

**Experiment, not installed.** The option `--no-with-normalise` (branch
`with-no-normalise`, `5f888531de`) skips the normalisation before `with`:

| Module, before manual fixes | Default | With the option |
|---|---|---|
| `HN.Variational` | 85.2 s, 6.5 GB | 3.3 s, 0.8 GB |
| `Arithmetic.SmithValuation` | 20.6 s, 3.9 GB | 4.0 s, 1.0 GB |
| `Finite.AbelZero` | 9.7 s, 2.4 GB | 3.2 s, 0.7 GB |
| `Arithmetic.DegreePrice` | 11.3 s, 2.6 GB | rejected |

`DegreePrice` needs `i + 0` to be evaluated, so the option cannot be the default.

**Experiment: one loaded Agda for many checks** (Aegle `50b41e7`,
[tools/agda-server](../tools/agda-server/README.md)). One process loads the
interfaces and then forks once per check. The copies share the loaded memory.

| Six modules | Time | Peak memory |
|---|---|---|
| One after another | 69.2 s | 1.8 GB |
| In parallel, separate processes | 29.4 s | 7.7 GB |
| In parallel, forked | 28.4 s, plus 7 s loading once | 2.4 GB |

It saves memory, not time. The results agreed with separate checks in 10 of 10 cases.
It is not yet connected to the check script.

## 4. Finding existing lemmas: Aegle

Aegle is a search engine for Agda statements, stored in PostgreSQL. Our work is on
the branch `import-and-outline`.

### Indexing

| Change | Commit | Measured effect |
|---|---|---|
| Large literals are not expanded into `suc (suc …)` | `a0bff10` | test with 2 definitions: 31.2 GB before, 0.2 s after |
| Functions without a termination proof are not unfolded | `fb8e6ee` | 41 modules: killed after 600 s before, 1.2 s after |
| Time limit per definition | `61e0817` | fallback takes about 1 ms |
| Resumable indexing | `bffad81` | 1,366 modules: 177 s in full, 42 s when nothing changed |
| Incremental indexing, one library at a time | `43a1c5c` | not measured separately |
| Failed modules are recorded and skipped | `0b67c63`, `2197600` | not measured separately |
| Single files are added after a successful check | `7750bce`, `0616dc0` | new files are found without a rebuild |

A complete rebuild of the current index took 4 h 6 min. It covered 4,173 modules
against 4,572 in the active index, because some modules ran out of memory and
blocked those importing them. We kept the active index. Adding single files avoids
this rebuild.

### Commands for agents

| Command | Purpose | Commit |
|---|---|---|
| `find` | search by a pattern in Agda syntax | `9986948` |
| `lookup` | show a declaration by name | `bb6dda0` |
| `deps`, `uses` | what a statement mentions, and what mentions it | `8c1eb3d` |
| `import`, `outline` | suggest an import, list a module | `13d2ecf`, `3c13388` |
| `apply` | lemmas for a goal, with the remaining premises | `1104c3b` |
| `analogues` | theories developed twice | `99e474c` |

Typical times on 100,236 statements: `outline` 0.19 s, `lookup` 0.25 to 0.32 s,
`uses` 1.1 s, `find` 1.0 to 3.1 s.

### Experiment: an index from constants to statements

`uses` scans all stored statements for a name. A table that lists the statements
mentioning each constant replaces that scan.

| Method | Time of the SQL step |
|---|---|
| Scan | 864 to 881 ms |
| Scan with lz4 compression | 623 to 636 ms |
| Scan without the 802 statements of 200 kB or more | 105 to 130 ms |
| Index | 1 to 2 ms |

The table has 882,595 pairs, takes 66 MB, and was built in 11 s. It does not yet
cover the 802 largest statements, which hold 888 MB.

We compared the answers for four names. Three agreed: 211, 134 and 0 statements.
For `Matrix.Base.Matrix` the scan returned 3,573 and the index 3,047. The 526 extra
results contain no exact reference to the name, so they are false matches of the
scan. We have not measured the complete `uses` command with the index.

### Experiment: Lean statements

We extracted about 195,000 theorem statements from mathlib4 in 3.7 s, and 888,000
from TauCeti in 33.7 s. Compressed, they take 51 MB. A text search takes about 0.1 s.
"Smith" with "det" gave 19 hits, including `exists_mul_mul_eq_diagonal`. "Convex hull"
with "perimeter" gave 9, mostly irrelevant.

The plan is to store them in the same database but show them separately, after the
Agda results, as "port needed". A Lean theorem cannot be used in an Agda proof directly.

## 5. Proof search

`agda-session` keeps Agda running, fills holes and tries short proofs (Aegle
`348f6d1`, `d8bd8eb`, `7756370`, `11fc45e`). Every proof it proposes is checked by
Agda. We removed the proofs of lemmas sampled from our library and asked for new ones.

| Sample | Agda's Auto | `agda-session`, any method |
|---|---|---|
| Current version, seeds 5 and 6 | 24 of 60 | 32 of 60 |

An older version solved 28 against 22 on a different sample, so the two versions
cannot be compared.

## 6. Refactoring the library

Commits that start with `Refactor:` replace repeated proofs by a common abstraction.
On 24 December, 23 commits added 1,599 lines and removed 1,918. ATG's
`docs/REFACTOR-IMPROVEMENTS.md` lists them.

The polynomial libraries lost 995 lines and gained 470. Checking them took 166.5 s
before and 161.3 s after, one run each, which is too close to call a speed-up.
Shared abstractions made the code smaller, but not measurably faster.

## 7. What did not work

| Idea | Result | Lesson |
|---|---|---|
| Tuning PostgreSQL per connection | `find` 3.1 → 2.7 s, `uses` unchanged | change what is read, not how |
| lz4 compression | about 28% faster scan | an index was 400 times faster or more |
| First two versions of the constant index | one table was empty, one failed on invalid text | check the answers before the timings |
| Replacing `with` in `ClipPerimeterFinite` | no change | an inferred `_` was the cause; find the cause first |
| Faster lookup of module origins (`perf/module-origin-map`, `edf4252`) | 73.1 and 67.7 s against 73.4 and 76.3 s | within noise, not adopted |
| Not unfolding references to copies in Aegle | no change | |
| `--nonmoving-gc` | Agda crashed | |
| Retrying a module after it ran out of memory | no benefit, removed | record the failure and continue |
| Proof search without a time limit | ran for 15 min | limit each question |
| Translating Lean statements to Agda with a script | rejected before building | index them as they are |
| Import suggestions as a large saving | 290 of 334 such errors were already fixed without a search, in 3 s (median) | measure the problem first |
| `find` for general notions such as injectivity | no results if the library writes the definition out | search needs both forms |
| Scratch files in `/tmp` | used 9 GB of memory | `/tmp` was in memory on this computer |

Agents also stopped using the search after one unexplained empty result. `find` now
explains empty results and shows close matches (`f106245`).

## 8. Limits of these measurements

- Everything was measured on one computer, often with other work running.
- Most timings are single runs. We say so where we took the best of several.
- The check log compares periods, not the same tasks with and without a change.
- We have not measured how much sooner a theorem is finished. That is the figure that
  matters most.

An earlier note said that `-A256M` lowered the median time of a passed check from
7 s to 4 s. The log does not support this: in the hours before the change the median
was 3 s, mostly from bulk checks of small modules. Only the repeated runs in the
summary table count as evidence.

## 9. Next steps

1. Build the constant index next to the active one, include the large statements,
   compare the answers, then switch.
2. Use it to narrow `find`.
3. Add the Lean statements as a separate group of results.
4. Connect the shared Agda process to the check script and try it with one agent.
5. Compare a full working day before and after, with the same number of agents.

## Reproducing

```sh
git show COMMIT                       # any commit named above, in its repository
python3 ~/agda_research/agda-stats.py # check log: throughput, waiting, memory, failures
python3 tools/agent-stats.py --days 2 # aegle: agents' calls, sleeping, repeated checks, empty searches
/usr/bin/time -v agda FILE.agda +RTS -A256M -M3G -RTS
```

Most commits are on local branches and have not been published.

## Progress log

Add new results on top. Give the date, change, commit, before, after, and how it was
measured.

| Date | Change | Commit | Before | After | Method |
|---|---|---|---|---|---|
| 28 Dec | Four refactors: spans and word sums, `Matrix.Concat`, one Frobenius proof, `let` instead of `with` | table in agda-tensor-geometry `docs/REFACTOR-IMPROVEMENTS.md` | 1,681 lines removed | 1,316 lines added: 365 fewer; two slow modules 441 s → 16 s together | `git show --numstat` on `.agda` files; `agda-check-times.tsv` |
| 27 Dec | `agda-server`: short checks fork from one Agda with the common modules loaded | agda-tensor-geometry `a64d113` | 24 modules, six at a time: 46.4 s | 17.1 s, same 24 verdicts; 0.13 GB median for each check | one run each, interfaces of the 24 modules removed first, imports checked |
| 26 Dec | `find-shapes` with more shapes in `agda-refactor-shapes`; `fp-opportunities` and `aegle shapes` are kept next to it | aegle, this commit | two searches with overlapping laws, one with laws written in Haskell | 11 shape modules in Agda; functors, monads, profunctors, naturality, Yoneda and Tambara modules added; 2,165 operations with a shape | 87 tool tests; the whole search takes about 60 s; 9 hand-proved lemmas of the old search are not found |
| 26 Dec | `find-shapes` reads its search patterns from an Agda library, `agda-refactor-shapes`; one preservation law for the multilinear extension | aegle `4edd191`; agda-polynomial-algebra `2640fb4` | `mle-cong`, `mle-scale` and `mle-zero`: three inductions | one induction, three corollaries, statements unchanged | 84 tool tests; the module and 10 client modules in three libraries pass; search takes about 35 s |
| 26 Dec | Remaining sum laws, one certificate proof, and removal of the planar model without an instance | agda-tensor-geometry `2cfb279`…`41e2287`, linear-algebra `872227c`, qec `9462395`, math `00666ec`…`71d71ab` | separate inductions; three copies; vacuous theorems | about 430 fewer lines in agda-tensor-geometry; no theorem weakened | all top clients of the changed modules pass with patched Agda |
| 26 Dec | `fp-opportunities` finds monads and lenses; the fusion law of polynomial evaluation replaces separate proofs | aegle `c578b60`, `720a7f9`; agda-polynomial-algebra `29a475b` | fusion proved separately in 5 places | one law, 5 instances, statements unchanged | 78 tool tests; 5 modules of the library and 8 top clients in agda-tensor-geometry pass |
| 25 Dec | `Coding.KaikkonenRosendahl`: leaders certified by adding columns; expensive step proved for a variable | agda-coding-theory `4ab0caa` | 514 s | 23 s | `--profile=definitions`, one run each, imports checked; the old run shared the machine with other checks |
| 25 Dec | One sum over binary words, `Probability.BinarySums` | agda-probability `9ea4b9a`, agda-coding-theory `8f57068` | 8 more inductions | 17 lines fewer | 26 top clients (72 dependents) pass; `CoordinateMonotonicityExample` 195 s both |
| 2026-12-24 | `find`: indexes on the parts of names, one parallel scan, concurrent decoding | aegle `89f6933` | 1.3–5.8 s | 0.9–2.5 s, the same results | seven patterns on the index of 171,000 definitions, one run each, two or fewer Agda checks running; the version before already had the new database indexes |
| 2026-12-24 | The active index covers agda-unimath, agda-categories, agda-hott, agda-stdlib-classes and agda-stdlib-meta | aegle `09f30a2` | 100,687 definitions; `lookup ⊔-comm` and the composition of natural transformations gave nothing | about 171,000 definitions; both found. `find` is slower: 2.2–7.3 s against 1.4–5.8 s | index built from interfaces in 54 min (last run, resumed); definitions counted per module in both; four patterns, two runs each |
| 2026-12-24 | `add` and `index` stop computing a module key at the first import without a record | aegle `1bba68a` | adding `ModPExample` had not finished after 4 min, and held the queue of all agents | 12 s for a call with three such modules | one trial with the old version, one with the new, on a copy of the metadata; two of the three were already indexed by then; regression test with 2^60 import paths |
| 2026-12-24 | The Lean search and the way modules reach the index are described in both `AGENTS.md` | ATG `2e4e868`, `b24e8cb` | 0 calls of `lean-statements` in the ATG transcripts of a day | to be counted after a day | a tool that is not in the agents' instructions is not used |
| 2026-12-24 | `agda-check.sh` uses the log entry of the dependency being checked: repeats once with the memory it needed before, and allows it 1.5 times its last time | ATG `43aa6d5` | two checks of `A10HypsWL` lost 28 of the 64 min of checking in one hour: 6 GB, but `A10AllFinal6` needs 8 GB | one repeat with 8 GB, checked modules kept; effect on agents not yet measured | six cases with a stand-in for Agda; one normal check |
| 2026-12-24 | `agda-slow` names imports checked first and does not count them for the limit | this commit | "stopped after 60 s" while Agda still checked imports | reports the imports, then the definitions of the file | two small modules without interfaces, limit 1 s |
| 2026-12-24 | State a lemma for every ordered domain, then apply it to `Rad` (`OpenFactsSubAdd`) | none (experiment) | 864.9 s | 16.6 s | cold check of one module, dependencies current, `-M6G`, one run each on a busy machine; with `-A256M` the original and 15 dependencies took 464 s |
| 2026-12-24 | `lean-statements` marks proofs that name a classical principle (`CLASSICAL`) and ranks them a little lower | this commit | no mark | 10 of 400 sampled proofs carry the mark | text of the proof only; classical axioms used through lemmas or `simp` are not seen, so no mark does not mean constructive |
| 2026-12-24 | All chosen Lean repositories loaded: 10.2 million statements, 5.3 GB | none (data) | 14 queries: 8 first, 10 in the first 5, 12 in the first 50 | 7 first, 9 in the first 5, 12 in the first 50 | same queries; four of them, with one result asked for, take about 1 s each; the ranking test asks for 20,000 and takes up to 74 s |
| 2026-12-24 | `agda-wait FILE`: return when the check of a working tree has ended | `79c23f3` | agents slept a guessed time: 6.0 h of sleeps in 24 h outlasted the check, 3.1 h too long, median 50 s | returns about 1 s after the check; effect on agents not measured yet | agent transcripts matched with the check log |
| 2026-12-24 | `lean-statements`: search about five million Lean statements, read as text | `2877e2b` | statement text only: 6 of 14 sources first, 7 in the first 50 | common words dropped, file names read: 8 first, 10 in the first 5, 12 in the first 50 | 14 theorems ported earlier, so the source is known; queries written knowing the sources, so optimistic |
| 2026-12-24 | `lean-statements` starts from the statements when the file name supplies one word | `2877e2b` | 14 queries about 73 s, slowest 38 s | 32 s, slowest 10 s; same ranks | same queries, one run each; the first run also read from disk |
| 2026-12-24 | `agda-slow` names slow definitions also when the check does not finish | `dc3ac46` | exit 77 or 251 names no definition | names them within 60 s | `PolygonHull`: 31.3 s for the lemma to which Agda's own profile gives 24.8 s |
| 2026-12-24 | `agda-session solve` tries nearby lemmas, reflexivity under module aliases, and parts of the goal | `e368900` | trial goals 0 of 20; random lemmas 25 of 38 in 283 s | trial goals 8 of 20; random lemmas the same 25 of 38 in 389 s | methods `direct` and `equations`; the changes were made while looking at the trial goals, so only the random lemmas (seeds 71, 72) are an independent test, and they show no gain |
| 2026-12-24 | `agda-session` prints only instantiated modules for its table of lemmas | `e368900` | 48.9 s | 12.8 s | one goal of `DegreeBudget`, each question timed; the slow version was never released |
| 2026-12-24 | `find` reads a single letter as a variable, not as the operator `_P_` | `7a227f8` | `All P xs → x ∈ xs → P x` finds nothing | finds `All.lookup` | 37 tests; four queries with other operators give the same results |
| 2026-12-24 | `lookup` accepts the last part of a module name | `7a227f8` | `All.tabulate` not found, 2.3 s | found, 0.3 s | five names, old and new program |
| 2026-12-24 | Trial: four small agents on 20 lemmas that `agda-session` had not proved | none | 0 of 20 (`agda-session`) | 20 of 20, 44 to 80 s per agent in parallel | statements compared, all files checked again; easy lemmas, no comparison with the present way of working |
| 2026-12-24 | `agent-stats` counts sleeping separately | this commit | hidden under "read" | 12.8 % of tokens in steps that sleep | ATG transcripts of three days; weights: output 5, cache write 1.25, cache read 0.1 |
| 2026-12-24 | `outline` accepts part of a module name | `3c13388` | full name required | any part | 36 tests pass |
