# xy-marginal-bounds

Companion code, Monte Carlo data, manuscript sources, and Lean 4 formal verification for:

> **Algebraic Correlation Bounds in the Two-Dimensional $1/r^4$ XY Model**  
> Lei Wu, Haonan Sui, Qi Zhu, and Pei Wang

## Overview

We prove a uniform algebraic upper bound on the two-point spin correlation and squared magnetization in the two-dimensional compact classical $XY$ model with marginal long-range $1/r^4$ ferromagnetic interactions at every finite temperature, excluding logarithmic quasi-long-range order.

## Repository Structure

- `prl_xy/` — Manuscript and Supplemental Material sources, figures, and numerical observable routines:
  - `manuscript.tex`, `manuscript.pdf` — Main manuscript
  - `supplemental_material.tex`, `supplemental_material.pdf` — Supplemental Material
  - `prl_refs.bib`, `prl_authors.tex` — Bibliography and author list
  - `figv2/make_figv2.py` — Publication figure generation script (Figs. 1–3)
  - `figv2/gen_extra_data.py` — Equilibrated $L=128$ snapshots and $L=64$ Wolff cluster replicas
  - `figv2/data/`, `figures/marginal_replicas.csv` — Per-replica Monte Carlo data used in Figs. 1 and 2
  - `marginal_observables.py`, `check_marginal.py` — Observable computation and verification scripts
- `lean/` — Lean 4 (`v4.12.0`) formal verification of the finite-volume endpoint theorem:
  - `XYContour.lean` — Complex contour translation integral identity
  - `XYMarginalLattice.lean`, `XYMarginalOuter.lean`, `XYMarginalShells.lean`, `XYMarginalEnergies.lean` — Uniform finite-volume estimates
  - `XYMarginalTheorem.lean` — Main endpoint envelope theorem, two-point and magnetization bounds, and exclusion of logarithmic decay
- `xy_compact_pilot.py` — Wolff single-cluster Monte Carlo sampler with long-range Poisson thinning

## Reproducibility

### 1. Lean 4 Formal Verification

Requires [Elan / Lean 4](https://github.com/leanprover/elan) (toolchain pinned in `lean/lean-toolchain` and mathlib pinned in `lean/lake-manifest.json`):

```bash
cd lean
lake exe cache get
lake build XYMarginalTheorem
```

### 2. Regenerate Publication Figures

Requires Python 3 with `numpy`, `scipy`, `pandas`, and `matplotlib`:

```bash
python prl_xy/figv2/make_figv2.py
```

### 3. Build Manuscript and Supplemental Material

```bash
cd prl_xy
tectonic manuscript.tex
tectonic supplemental_material.tex
```

## Acknowledgments

This work was supported by Science Challenge Project (Grant No. TZ2025016) and the National Natural Science Foundation of China (Grant Nos. 12502125, 12602565).

## License

This repository is released under the [MIT License](LICENSE).
