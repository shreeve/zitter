# 08 · Electron-impact fluorescence

[All 27 studies](../README.md) · Experiment · Use measured hemispheric line power for comparison with [#05](../05-gas-high-harmonics/README.md), with a separate angular acceptance for each.

**Metrology only.** At 23 µW/mA in band, a linear extrapolation to 500 W needs 21.7 kA even without optical losses.

[Egbert et al., EUVL 2006](https://euvlsymposium.lbl.gov/pdf/2006/posters/Metrology_ME/01-ME-01%20Egbert_EUVL2006.pdf#page=4) report silicon L-shell emission with two in-band hemisphere yields. Use those yields rather than the 12.5–15 nm total. The higher-power tube specifies 15 mA at 10 kV and over 300 µW in band. At 23 µW/mA a 15 mA tube would supply 345 µW before transfer.

The 10 kV electrical calculation is a scale comparison. Keeping yield fixed even at extreme power would require at least 217 MW of electron power for 500 W, with essentially all of that burden going elsewhere. Real target heating defeats the linear extrapolation much sooner. The measured yield is useful in mirror testing.

[Input assumptions and accounting](../00-common/README.md) · [Calculation](model.py) · [Results](results.csv) · [Lean check](Check.lean)
