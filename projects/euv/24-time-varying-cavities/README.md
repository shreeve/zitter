# 24 · Time-varying optical cavities

[All 27 studies](../README.md) · Model · Measure frequency shift and survival together at the shortest wavelength. [#22](../22-cascaded-conversion/README.md) has a related loss budget.

**Stop.** A 64-fold frequency increase needs 418 successive shifts at a 1% cap and 99.834% photon retention per shift to keep half.

A trapped mode can follow a changing resonance. [Tanabe et al.](https://arxiv.org/abs/0812.4144) demonstrated this in a silicon photonic crystal near 1,608 nm. [Time-dependent metasurfaces](https://www.nature.com/articles/s41467-019-09313-8) also produced shifted, broadened harmonic spectra. Neither provides a resonator spanning six octaves.

## Count the work done on the light

For a fixed longitudinal mode of an ideal nondispersive cavity, wavelength scales with optical path length. A single sweep from 864 to 13.5 nm must shrink that length to 1/64. With perfect photon retention, the tuner must supply 63/64 of the final energy. At half transfer that means 15.625 W seed and at least **984.375 W added to the light**, assuming every photon is in band. Lean checks this energy split and brackets the number of 1% shifts. Resetting the cavity while photons remain would reverse an adiabatic shift.

Grant a chain of independently retuned modes with perfect wavelength handoff apart from a per-step photon survival s. For a maximum fractional frequency increment d, choose N = ceil(log(64)/log(1+d)) equal shifts with ratio g = 64^(1/N). Apply work before loss at each step, with no recovery. The seed must supply Pout/(64 sᴺ). The sum of (g−1) times each incoming power is the ideal work on surviving and subsequently lost light. The table gives optical work only. It omits tuner inefficiency, switching energy and cooling. The hypothetical 1%, 5% and 10% increments are independent of the cited experiments.

## Check the last step in silicon

Using the [center f₂](../00-common/factors.csv) and an assumed solid density of 5 × 10²⁸ Si atoms/m³ gives an intensity attenuation length of about 0.59 µm at 13.5 nm. The table gives the silicon path that would exhaust one stage's entire half-survival loss allowance. At a 1% tuning cap it is about 1 nm. This equivalent bulk path tests absorption only. An evacuated mode could reduce overlap but would have to demonstrate adequate tuning with that same small overlap.

Reopen with simultaneous measurements of net frequency shift, photon retention, spectral purity and switching energy near the EUV end. A small optical cavity alone says little about the complete chain.

[Input assumptions and accounting](../00-common/README.md) · [Calculation](model.py) · [Results](results.csv) · [Lean check](Check.lean)
