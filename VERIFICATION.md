# Verification record

This audit certifies the stated infinite-chromatic witness theorem and its
stronger structural form. It does not assert that the separate extremal
clique-number question in Erdős Problem 130 has been solved.

Date: 2026-07-19

## Toolchain

- Lean `v4.30.0-rc2`, commit
  `3dc1a088b6d2d8eafe25a7cd7ec7b58d731bd7cc`
- Lake `5.0.0-src+3dc1a08`
- Mathlib commit `5450b53e5ddc75d46418fabb605edbf36bd0beb6`

The `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json` files pin the
toolchain and complete dependency graph.

## Commands

Run from the repository root:

```bash
lake exe cache get
./scripts/audit.sh
```

The audit script expands to the following principal checks:

```bash
rg -n '\bsorry\b|\badmit\b|\bsorryAx\b|\bnative_decide\b|\binterval_decide\b|^\s*(axiom|opaque|unsafe)\b' \
  --glob '*.lean' .
lake build Erdos130.MainTheorem Erdos130
lake env lean --trust=0 Audit.lean
```

## Results

- The complete library build succeeded with 3,184 Lake jobs.
- The source scan returned no matches.
- `#print axioms` reported exactly
  `[propext, Classical.choice, Quot.sound]` for:
  - `Erdos130.finite_specialization`;
  - `Erdos130.erdos_problem_130_strong_partial`;
  - `Erdos130.erdos_problem_130_partial`;
  - `Erdos130.erdos_problem_130_exact`;
  - `Erdos130.erdos_problem_130`; and
  - `Erdos130.Specialization.exists_injective_private_primes_for_multivariate_factors`.
- No audited declaration depends on `sorryAx`, a project-specific axiom, or a
  native-computation axiom.

The committed PDF was compiled from `paper/main.tex`; it has 10 US Letter
pages and records `Lloyd.H` as its author.
