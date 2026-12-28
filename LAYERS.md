# Layers and subjects

`layers.txt` assigns every module of our libraries to a **subject** (an established branch of mathematics) and every subject to a **layer**. `tools/layers` compares the imports with this assignment. It reads source files only, changes nothing and blocks nothing.

agda-math is left out: it is a buffer of ported mathematics, not a library for reuse.

## The rule

A module imports only its own subject and subjects of lower layers. Any other import goes the **wrong way**:

- **up**: a matrix module imports a Smith form module;
- **sideways**: a tableau module imports a tensor module, both in layer 8.

Agda already forbids cycles between modules. The rule also forbids cycles between subjects, so each subject can become a library, and two people can work on two subjects of one layer without waiting for each other.

`unsorted` holds the modules of agda-tensor-geometry whose names do not show a subject (`Arithmetic.*`, `Algebra.*` and others). Imports into it are counted apart, because the module needs a subject before the import can be judged.

## Commands

    tools/layers                       # all subjects and the wrong-way imports between them
    tools/layers valuations            # the wrong-way imports of one subject, module by module
    tools/layers --ready valuations    # can it become a library? what it needs, who uses it
    tools/layers --where Matrix.Base   # layer and subject of a module
    tools/layers --max 295             # exit status 1 if there are more than 295

## Changing the assignment

Edit `layers.txt`: one line has a layer, a subject, a library and module patterns; the longest matching pattern decides. Before moving code, ask whether the assignment is wrong. A subject placed too high produces many wrong-way imports that disappear when the line is corrected.

## Removing a wrong-way import

1. **Move the module.** It is general, and only its folder is specific.
2. **Split the module.** The client needs a lemma that does not use the rest of the file.
3. **Pass the result as a module parameter.** The lower module states what it needs; the higher one supplies it.
4. **Prove it again from lower layers.** A second proof is worth keeping when it is short or explains something: an elementary proof first, later a short proof as an instance of the general theorem. Say in both headers that the other exists.

Example of 1 and 2: the π-adic order imported a tensor module for the powers πᵏ, and a ring solver for rearranging products. The powers and four exponent laws moved to `Algebra.PowerFactor` (agda-number-theory). The tensor module now imports the powers from there.

## Extracting a subject

1. `tools/layers --ready SUBJECT` lists the wrong-way imports to remove first.
2. Look for the common core of the modules before moving them.
3. Prefer an existing library with the right dependencies to a new small one.
4. Move the modules, delete the originals in the same step (two libraries with one module name break their clients), and check all clients.
5. Correct `layers.txt` and run `tools/layers` again.

## How the subjects were chosen

By established branches of mathematics, then compared with a clustering of the import graph (Leiden algorithm, 3,117 modules, 16,036 imports). The clustering found 20 to 22 large groups with modularity about 0.81; the present libraries have 0.30, so imports follow subjects more closely than libraries. The groups change between runs (agreement 0.63 to 0.75) and depend on each other in both directions, so they suggest subjects but do not define libraries.

Related work: Mathlib checks forbidden imports between directories with its [`directoryDependency` linter](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/Tactic/Linter/DirectoryDependency.lean). The Leiden algorithm: [Traag, Waltman and van Eck, 2019](https://arxiv.org/abs/1810.08473).
