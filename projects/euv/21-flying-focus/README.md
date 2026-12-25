# 21 · Photon acceleration with a flying focus

[All 27 studies](../README.md) · Simulation · Compare with [#25](../25-moving-ionization-fronts/README.md), where a single moving boundary replaces the extended gradient.

**Stop.** Even redirecting all 43 µJ of the published estimate into band would demand 130 MW of optical drive at half transfer.

A bright moving focus ionizes the gas just as a second pulse passes through. Photons on a rising density gradient shift to shorter wavelengths. The attraction is continuous tuning. Different parts of the pulse experience different gradients.

[Howard et al., Fig. 3 and Eqs. 4 and 8](https://arxiv.org/pdf/1905.00098) simulated a 400 nm witness over roughly 1 cm, with 91 to 174 nm across the pulse. All of that span misses our window. The authors estimate 43 µJ out for a 170 µJ witness and a roughly 5.6 J drive. The quoted 25% concerns only the witness. The ratio to the rounded total input is **7.68 parts per million**.

## Two separate tests

* Extend the squared frequency gain minus one linearly with distance at each endpoint, using its own effective gradient. The fastest ray needs about 48 cm to reach center. At that length the slowest ray still lands near 28 nm. The table also centers on the short edge to give the fast rays more room. To illustrate spectral selection, assign equal energy per unit pulse coordinate u from 0 to 1 and approximate the first-centimeter wavelength by 91 + 83u² nm. Invert the ray map at both acceptance edges. This approximate fraction ignores changes to the pulse envelope and depletion. It cannot determine the FWHM. A longer plasma would have to maintain the gradient and guiding.
* Give the device every one of the estimated 43 µJ at 13.5 nm, without charging for the longer plasma or further losses. Even lossless collection needs 11.6 million shots/s and 65 MW of drive. These are conditional requirements at that yield. The original calculation produces no such line. Lean checks the half-transfer power inequality by cross multiplication.

The interaction length alone looks compact. The drive budget fails even before spectral selection. Reopen with measured narrowband yield **per joule of both pulses**, including any guiding or auxiliary lasers, and a credible average-power scaling plan. A 100 kW optical installation with half transfer needs 1% in band, over 1,300 times the estimated total conversion.

[Input assumptions and accounting](../00-common/README.md) · [Calculation](model.py) · [Results](results.csv) · [Lean check](Check.lean)
