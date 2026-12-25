# 03 · Inverse Compton scattering

[All 27 studies](../README.md) · Model · Use this as the incoherent control for the bunched design in [#20](../20-hybrid-electron-laser/README.md).

**Stop incoherent baseline.** The CO₂ reference focus gives about 65 µW before transfer. It reproduces the incoherent part of #20.

Use the [Gaussian collision luminosity](https://www.mdpi.com/2076-3417/13/4/2645) at 77 pC per collision and an assumed 710 kW circulating. The [optical cavity result](https://pubmed.ncbi.nlm.nih.gov/39602775/) does not demonstrate this at both pumps. With laser intensity radius w, electron rms r, and N particles, multiply incident power by NσT/[2π(r²+w²/4)] and the on-axis energy ratio L/λ. Average the accepted energy over the rest-frame Thomson angular law. Integrating the cubic polynomial directly cross-checks the separate Gaussian spectral integral in #20.

At 50% delivery the 10.6 µm case with w = 50 µm and r = 4 µm needs more than ten million times the assumed 710 kW of circulating optical power. No gain, electron spread, diffraction loss, or nonlinear broadening is included. Higher charge or smaller spots cannot be extrapolated indefinitely. A coherent interaction is a separate case.

[Input assumptions and accounting](../00-common/README.md) · [Calculation](model.py) · [Results](results.csv) · [Lean check](Check.lean)
