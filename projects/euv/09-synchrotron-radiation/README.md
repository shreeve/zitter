# 09 · Synchrotron bending magnet

[All 27 studies](../README.md) · Model · A larger port requires matching more angular spread to the scanner. [#10](../10-magnetic-undulator/README.md) tests periodic bending.

**Stop single port.** The broad spectrum and small accepted arc dominate the budget.

Use the [USPAS bending-magnet spectrum](https://uspas.fnal.gov/materials/14UNM/L12_RingLightSources.pdf#page=32). The ideal uniform ring loses 4παℏc γ⁴/(3ρ) per turn. Its normalized spectral shape is x times the integral of K₅/₃ from x to infinity, divided by 8π/(9√3). The script integrates this exactly in scaled photon energy inside a numerical Bessel integral. It checks convergence at two resolutions.

Assume 0.5 A stored, a single 10 mrad horizontal port, unlimited vertical acceptance, and 50% downstream transmission. The port captures only 0.01/(2π) of uniform bending radiation. These are illustrative values, unrelated to a particular ring. Extracting many more ports would require separate transport and phase-space matching. Moving to periodic magnets or correlated electrons changes the model (#10 or #02).

[Input assumptions and accounting](../00-common/README.md) · [Calculation](model.py) · [Results](results.csv) · [Lean check](Check.lean)
