# Integer-Distance Graphs in General Position

[![Lean verification](https://github.com/cat-stack-boop/erdos-130-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/cat-stack-boop/erdos-130-lean/actions/workflows/lean.yml)
[![Lean 4.30.0-rc2](https://img.shields.io/badge/Lean-4.30.0--rc2-blue.svg)](https://lean-lang.org/)

**Author:** Lloyd.H

This repository contains the Lean 4 formalization and accompanying manuscript
for a partial solution to
[Erdős Problem 130](https://www.erdosproblems.com/130). It answers
affirmatively the explicit subquestion asking whether the chromatic number can
be infinite.

The construction produces a countably infinite set \(A\subseteq\mathbb R^2\)
in full general position whose integer-distance graph is a disjoint union of
finite connected triangle-free graphs with unbounded chromatic number.
Consequently,

\[
\chi(G(A))=\aleph_0
\qquad\text{and}\qquad
\omega(G(A))=2.
\]

This is stronger than the existence of an infinite-chromatic example: the
graph is triangle-free and has finite connected components of unbounded
chromatic number. However, \(\omega(G(A))=2\) concerns this particular
constructed set only. The work does **not** determine how large
\(\omega(G(B))\) can be as \(B\) ranges over all planar sets in full general
position; that extremal clique-number question remains open.

[Read the compiled manuscript](paper/Integer_Distance_Graphs_in_General_Position.pdf).

## Verify the Lean development

The repository pins Lean 4.30.0-rc2 and Mathlib commit
`5450b53e5ddc75d46418fabb605edbf36bd0beb6`. With
[elan](https://github.com/leanprover/elan) and
[ripgrep](https://github.com/BurntSushi/ripgrep) installed, run:

```bash
lake exe cache get
./scripts/audit.sh
```

The audit scans the release sources for proof holes and project-specific
axioms, builds the complete theorem closure, invokes Lean with `--trust=0`,
and checks the axiom reports for the six audited declarations.

## Main declarations

| Declaration | Meaning |
|---|---|
| `Erdos130.finite_specialization` | Faithful finite realization in full general position |
| `Erdos130.erdos_problem_130_strong_partial` | Strong form of the infinite-chromatic witness, including finite components, exact chromatic cardinal, and clique number two for that witness |
| `Erdos130.erdos_problem_130_partial` | Affirmative answer to the explicit infinite-chromatic subquestion |

The original declarations `Erdos130.erdos_problem_130_exact` and
`Erdos130.erdos_problem_130` are retained as compatibility aliases. In the
former name, “exact” refers to the exact invariant values and structural
properties of the exhibited set, not to a determination of the global
clique-number extremum in Problem 130.

The three declarations are assembled in
[`Erdos130/MainTheorem.lean`](Erdos130/MainTheorem.lean). The exact theorem
statement is defined in
[`Erdos130/TopLevelConditional.lean`](Erdos130/TopLevelConditional.lean), using
the graph-theoretic predicates from
[`Erdos130/Definitions.lean`](Erdos130/Definitions.lean).

## Repository guide

- [`Erdos130/`](Erdos130/) contains the 34 production Lean modules in the
  theorem's local import closure.
- [`Erdos130.lean`](Erdos130.lean) is the library entry point.
- [`Audit.lean`](Audit.lean) prints the axioms of the public declarations and
  the private-prime existence theorem.
- [`VERIFICATION.md`](VERIFICATION.md) records the checked toolchain, commands,
  and results.
- [`docs/PROOF_MAP.md`](docs/PROOF_MAP.md) maps the manuscript's proof layers
  to the Lean modules.
- [`paper/`](paper/) contains the LaTeX source and compiled manuscript.

## Trust boundary

The release sources contain no `sorry`, `admit`, `sorryAx`, custom `axiom`,
`opaque`, `unsafe`, `native_decide`, or `interval_decide` declaration. Every
audited theorem depends only on Lean and Mathlib's standard
`propext`, `Classical.choice`, and `Quot.sound` axioms.

The exact pinned dependency revisions are recorded in
[`lake-manifest.json`](lake-manifest.json). Generated `.lake` dependencies and
build artifacts are deliberately excluded from version control.

## Build the paper

With [Tectonic](https://tectonic-typesetting.github.io/) installed:

```bash
cd paper
tectonic main.tex
mv main.pdf Integer_Distance_Graphs_in_General_Position.pdf
```

The authoritative source is [`paper/main.tex`](paper/main.tex). The committed
PDF is a release snapshot of that source.

## AI-use disclosure

OpenAI Codex was used in developing the mathematical proof, constructing the
Lean formalization, and preparing the manuscript. The claims represented by
the audited declarations are checked by the Lean kernel; the reproducible
commands and trust boundary are recorded above and in
[`VERIFICATION.md`](VERIFICATION.md).
