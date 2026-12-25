# 04 · Dielectric laser accelerator

[All 27 studies](../README.md) · Component · Require current and emittance at the radiator entrance. [#03](../03-inverse-compton-scattering/README.md) shows why injector energy alone is insufficient.

**Component only.** At 1% conversion and 50% transfer, a 6.66 MeV driver needs about 15 mA of usable current.

A DLA supplies electron energy. It needs a radiator such as #03, #11, or #20. [The alternating-phase focusing demonstration](https://pubmed.ncbi.nlm.nih.gov/38457729/) reports up to 23.7 keV energy gain. The calculation divides the required kinetic gain from an assumed 100 keV injection by that value. These are illustrative stage equivalents, with no guarantee of chaining identical stages, transfer, or sustained operation.

Even assuming a high 1% electron-to-in-band efficiency, 6.66 MeV at 100 MHz needs 150 pC per pulse delivered into the radiator acceptance. At 277 stage equivalents, 99% charge retention per stage leaves about 6%. The actual low-gain Compton case performs far worse. Require a measured six-dimensional beam distribution and usable average current at the target energy rather than a gradient record.

[Input assumptions and accounting](../00-common/README.md) · [Calculation](model.py) · [Results](results.csv) · [Lean check](Check.lean)
