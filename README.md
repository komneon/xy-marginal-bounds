# xy-marginal-bounds

**[Algebraic Correlation Bounds in the Two-Dimensional $1/r^4$ XY Model](prl_xy/manuscript.pdf)**

Lei Wu, Haonan Sui, Qi Zhu, and Pei Wang

[Supplemental Material](prl_xy/supplemental_material.pdf) · [Letter source](prl_xy/manuscript.tex) · [Supplement source](prl_xy/supplemental_material.tex) · [Figure 2 table](prl_xy/figv2/data/torus_summary.csv)

## Results and scope

For periodic square lattices, the two-point function of the zero-field classical XY ferromagnet is bounded by an inverse power of distance whenever the reduced couplings satisfy $0 \le J_{ij} \le \Gamma h_{ij}^{-4}$. The same exponent bounds the mean squared magnetization as a function of system size. This excludes inverse powers of logarithms for both observables. The exponent in the bound need not be sharp.

For a tail $g h^{-4+\delta}$ beyond the nearest neighbors, fix the nearest-neighbor coupling $K$ and a number $G>g>0$. For $0<\delta\le 1/8$ the proof uses trial fields of radius at most $M=(G/g)^{1/\delta}$ and retains every bond. The thermodynamic limsup of the squared magnetization is bounded by $A M^{-\alpha}$ with constants depending only on $K,G$. At fixed $K,g$ it vanishes faster than any power of $\delta$ as $\delta$ decreases to zero.

## Check the proofs

Use [Elan](https://github.com/leanprover/elan) with the toolchain and mathlib versions pinned in [lean/](lean/). Run the following commands from the repository root.

```sh
cd lean
lake exe cache get
lake build XYMarginalTheorem XYDetunedTheorem
lake env lean XYMarginalTheorem.lean
lake env lean XYDetunedTheorem.lean
cd ..
```

The last two Lean invocations print the axiom dependencies. The final theorems use only `propext`, `Classical.choice`, and `Quot.sound`.

| Result | Entry point |
| --- | --- |
| Finite-volume contour translation and iteration | [XYContour](lean/XYContour.lean), [XYIteration](lean/XYIteration.lean) |
| Endpoint envelope, physical correlations, finite-size magnetization and logarithmic exclusions | [XYMarginalTheorem](lean/XYMarginalTheorem.lean) |
| Tail sums and capped field costs | [XYDetunedTail](lean/XYDetunedTail.lean), [XYCappedFields](lean/XYCappedFields.lean), [XYDetunedEnergies](lean/XYDetunedEnergies.lean) |
| Thermodynamic limsup at fixed cap | [XYCappedMag](lean/XYCappedMag.lean) |
| Full interaction below the endpoint | [XYDetunedTheorem](lean/XYDetunedTheorem.lean) · `detunedPairs`, `detunedOrder`, `detunedFlat` |

The vector-spin projection, comparison lower bounds, twist curvature and harmonic analysis are analytic arguments in the Supplemental Material.

## Reproduce the figures

Use Python 3 with NumPy, SciPy, pandas and Matplotlib. The script below reads the archived measurements, recomputes the [Figure 2 table](prl_xy/figv2/data/torus_summary.csv) for all 184 combinations of size, coupling and radius, and calls [make_proposal.py](prl_xy/figv2/make_proposal.py) to render the figures in PDF, SVG and PNG formats.

```sh
python prl_xy/figv2/make_figv2.py
```

- [Figure 1](prl_xy/figv2/fig1_mechanism.pdf) uses a deliberately selected patch from the [spin snapshot](prl_xy/figv2/data/snapshot_L128_K1.00.npy) to illustrate both signs of the local bond curvature.
- [Figure 2](prl_xy/figv2/fig2_torus_data.pdf) reads the [$L=64$ chain means](prl_xy/figv2/data/L64_replicas.csv) and [$L=128$ half-chain means](prl_xy/figures/marginal_replicas.csv). The two blocks of each longer chain are averaged first. Each pointwise 95% Student interval uses 12 independent chains. The denominator of `ratio` is the Gaussian correlation at the same size and couplings. The inset uses `D_ratio`, the measured shell curvature divided by the harmonic sum over that shell. The column `C_harmonic_nn` gives the Gaussian control with the tail removed.
- [Figure 3](prl_xy/figv2/fig3_rotations_boundary.pdf) shows the [three imaginary shifts](prl_xy/figv2/data/figure3a_shifts.csv), [shell sums](prl_xy/figv2/data/figure3b_sums.csv), [correlation bound](prl_xy/figv2/data/figure3c_bound.csv) and [trial radius](prl_xy/figv2/data/figure3d_radius.csv). The radius limits the trial fields while retaining every interaction. No exponents are fitted to the Monte Carlo data.

[xy_compact_pilot.py](xy_compact_pilot.py) implements the Wolff sampler with long-range Poisson thinning. The sampler check requires Numba. The warmup diagnostic reads the original and [later measurement windows](prl_xy/figv2/data/L64_K2_warmup.csv) at $L=64$, $K=2$. It compares aligned and random initial states and computes the change paired by seed. Figure 2 uses only the original window.

```sh
python prl_xy/check_marginal.py
python prl_xy/marginal_observables.py --check-sampler
python prl_xy/figv2/check_warmup.py
```

To regenerate the later window after 32,000 cluster updates, run `python prl_xy/figv2/check_warmup.py --regenerate`. For the original simulations run `python prl_xy/figv2/gen_extra_data.py` for the snapshots and smaller square, and `python prl_xy/marginal_observables.py` for the larger square. These commands replace the archived inputs in the working tree, so use a separate checkout for a fresh run.

## Build the Letter and Supplemental Material

```sh
cd prl_xy
tectonic manuscript.tex
tectonic supplemental_material.tex
```

## Acknowledgments

This work was supported by Science Challenge Project (Grant No. TZ2025016) and the National Natural Science Foundation of China (Grant Nos. 12502125, 12602565).

## License

This repository is released under the [MIT License](LICENSE).
