# 22 · Cascaded frequency conversion

[All 27 studies](../README.md) · Model · The first unproven step is a useful 216 to 108 nm doubler. [#23](../23-multicolor-harmonics/README.md) tests an alternative to repeated doubling.

**Stop.** With a 100 kW drive and two favorable doublers, the four remaining stages need 39.8% geometric mean efficiency each.

Start with 864 nm. Six ideal doublers land at 432, 216, 108, 54, 27 and 13.5 nm. We grant the first two 80% and 50% energy efficiency respectively. These are placeholders. Assume zero loss between stages and a perfectly centered narrow output. The 100 kW case leaves 40 kW at 216 nm and must yield 1 kW before half transfer. Thus the last four efficiencies must multiply to 0.025 or more. Lean checks that even 39% at each falls short. Any one of those stages below 2.5% fails even if all the others are perfect.

**The first missing component is a power-scalable 216 → 108 nm doubler.** The [ABF experiment](https://pubmed.ncbi.nlm.nih.gov/41606317/) reported phase-matched doubling down to 158.9 nm. Its 5.9% efficiency and 4.8 mJ were measured at a different wavelength, 177.3 nm. Neither result supplies the third stage. Switching to an ordinary isotropic atomic gas also removes the bulk electric-dipole second-order response under single-color excitation. [Exceptions require additional physics](https://pubmed.ncbi.nlm.nih.gov/27596609/). Surfaces or applied fields warrant a new efficiency measurement.

## Bypass test

Move the seed to 810 nm. Two doublings yield 202.5 nm. A single 15th harmonic lands at 13.5 nm and is symmetry allowed. The table also tests two odd steps, ×3 and ×5. The single step would need **2.5% into that one accepted harmonic** if driven with the full 40 kW. This is the same residual efficiency requirement as for the four-stage product. See [#23](../23-multicolor-harmonics/README.md) for gas propagation. Reopen on a measured high-duty conversion chain, including intermediate absorption, linewidth, thermal management and total laser footprint.

Each row reports the required geometric mean and a sensitivity case with 10% per remaining stage. Ratios above one require extra power. No such pump is assumed.

[Input assumptions and accounting](../00-common/README.md) · [Calculation](model.py) · [Results](results.csv) · [Lean check](Check.lean)
