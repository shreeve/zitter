# 07 · Lithium transitions

[All 27 studies](../README.md) · Experiment · Keep this capillary separate from the dense plasma focus in [#27](../27-lithium-discharge/README.md). [#26](../26-stimulated-lithium/README.md) tests whether stimulated extraction can help.

**Stop 6 mJ baseline.** At 50% delivery the reported pulse yield requires 166,667 pulses/s.

The hydrogenic 2→1 estimate is (3/4) × 9 × 13.6057 eV, about 13.50 nm. [The lithium capillary experiment](https://pubmed.ncbi.nlm.nih.gov/18183094/) reported 6 mJ at the line and 75% of energy from a 0.6 mm spot. [Comparative lithium and tin spectroscopy](https://opg.optica.org/ol/abstract.cfm?uri=ol-32-8-997) provides another route to excitation.

Give the entire 6 mJ the benefit of in-band placement. Even 50,000 pulses/s would produce just 300 W before optics. Restricting collection to that spot and allowing 50% further transmission raises the required rate to 222,223/s rounded up. No sustained lifetime at that rate is established here. A separate recycled-ion proposal must supply 6.80 × 10¹⁹ useful transitions/s at 50% delivery. Even at a hypothetical billion escaping photons per ion per second that requires 68 billion emitting ions at once. A correct line energy says little about excitation, reabsorption, and extraction.

[Input assumptions and accounting](../00-common/README.md) · [Calculation](model.py) · [Results](results.csv) · [Lean check](Check.lean)
