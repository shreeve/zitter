# 10 · Magnetic undulator

[All 27 studies](../README.md) · Model · Coherent enhancement requires different physics, as in [#01](../01-free-electron-laser/README.md) or [#02](../02-steady-state-microbunching/README.md).

**Stop spontaneous baseline.** Even all wavelengths together give under 141 W at 0.5 A and 200 periods on fundamental resonance.

For an ultrarelativistic sinusoidal planar undulator, combine the [resonance and integrated radiation laws](https://catalogimages.wiley.com/images/db/pdf/9783527339860.excerpt.pdf#page=7). With peak K and period λu, the curvature term averages to K²(2π/λu)²/(2γ²). Integrating the relativistic Larmor loss and imposing λ = λu(1+K²/2)/(2γ²) gives total watts = (π α/3)(hc/eλ) I N K²/(1+K²/2). The ratio is below two. Assume independent electrons, a full undulator, and the on-axis fundamental at 13.5 nm. No collective gain.

This deliberately assigns every harmonic and off-axis ray to the target. Even then the 50% delivery threshold requires more than 712 ampere-periods. At 0.5 A this means over 1,424 periods, before angular rejection. Shortening the magnetic period lowers beam energy at fixed K while increasing the required peak field. It does not change that energy-per-period budget. Reopen only with coherent gain (#01 or #02), many more periods, or a materially larger current.

[Input assumptions and accounting](../00-common/README.md) · [Calculation](model.py) · [Results](results.csv) · [Lean check](Check.lean)
