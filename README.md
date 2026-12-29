# Arbitrary distortion in subquotients of superreflexive Banach lattices

Willy Nilsson · December 2026

[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Bibliography](references.bib)

The written proof treats arbitrary distortion of the entire space, including infinite-dimensional subquotients of superreflexive Banach lattices. It uses a single sequence of equivalent norms that works in all infinite-dimensional subspaces. The complex corollary keeps complex homogeneity even when the subspace tested is only real-linear.

## Scope of verification

The formal project is deliberately conditional. In [MaureyLogOptimizer.lean](lean/MaureyLogOptimizer.lean), `Maurey.IsWeightedLogMaximum.exists_norming_extension` derives a norming functional from a maximizer. In [MaureyVariableSignSystem.lean](lean/MaureyVariableSignSystem.lean), `Maurey.VariableSignSystem.exists_sequential_norms` and `Maurey.VariableSignSystem.arbitraryDistortion` give the final real conclusions from an admissible system. The manuscript explains the match of indexing, tests, and common bounds.

The interpolation model, list construction in every subspace, comparison of independent witnesses, spatial selection, satisfaction of the full hypotheses, and the complex extension are written arguments. A successful replay of the finite and conditional lemmas cannot certify these steps. The additional claims on whole spheres from the longer project draft are outside this edition. `verify.py` checks finite sign matrices, kernel identities and offsets.

## Lean replay

Lean 4.36.0 and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` are pinned. With elan installed, start at the repository root. The first run needs network access for the pinned dependencies.

```sh
cd lean
lake exe cache get
LEAN_NUM_THREADS=1 lake build MaureyChecks
LEAN_NUM_THREADS=1 lake env sh audit/replay.sh
cd ..
```

The local check compiled all 17 project modules against the pinned cached dependencies and ran `leanchecker -v` separately on each one. The audit inspected 320 theorem declarations including private and generated declarations. It found only dependencies from `propext`, `Classical.choice` and `Quot.sound`. This declaration count measures audit coverage. See [the audit program](lean/audit/Declarations.lean) and [the module list](lean/audit/modules.txt).

## Finite checks

Run each program from the repository root with Python 3.12. All use the standard library and require no network. Run with assertions enabled.

```sh
python3.12 -IB verify.py
```

## Typesetting

The bibliography is embedded in the manuscript. The separate BibTeX file is for reference checking. With a current TeX Live installation, use

```sh
for pass in 1 2 3
do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex || exit 1
done
```

OpenAI ChatGPT and Codex provided substantial assistance with mathematics, writing, review and verification. The author is responsible for the article. The project makes no claim of historical priority.
