# 18 · Nanophotonic electron radiation

[All 27 studies](../README.md) · Experiment · At 100 mA and half transfer, require 109 escaped photons per electron. Compare [#12](../12-smith-purcell/README.md).

**Hold for yield data.** A multilayer test demonstrated EUV enhancement. Its 60 eV design point corresponds to 20.66 nm.

[Uglov et al.](https://proceedings.jacow.org/IPAC2014/papers/thpme115.pdf) studied a 5.7 MeV electron beam and 50 Mo/Si bilayers with an 11.32 nm period. Their 60 eV value is an expected photon energy for one geometry. The observed enhancement should not be interpreted as calibrated 13.5 nm power.

As a first-order geometry check only, use vacuum specular Bragg matching λ = 2d sin(θ/2) for detector angle θ. At 135° the required period is about 7.31 nm. Actual response depends on dispersion, scattering, and absorption. At 100 mA with half transport the stack would need 109 escaping in-band photons per electron. No such yield follows from Bragg matching. Request a calibrated angular spectrum normalized to charge and a substrate heat budget. This is a stop on the evidence, not a limit on every engineered nanostructure.

[Input assumptions and accounting](../00-common/README.md) · [Calculation](model.py) · [Results](results.csv) · [Lean check](Check.lean)
