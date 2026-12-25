# 17 · Stimulated EUV emission

[All 27 studies](../README.md) · Experiment · [#26](../26-stimulated-lithium/README.md) estimates the energy available in the gain tube. [#27](../27-lithium-discharge/README.md) evaluates spontaneous light separately.

**Stop reported duty.** Li III gain was reported at 13.5 nm itself. The demonstrated pump repetition was 2 Hz.

[Physical Review Letters 77, 5206](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.77.5206) reports amplification at 13.5 nm in a LiF capillary. This is stronger wavelength evidence than [13.2 nm cadmium lasing](https://pubmed.ncbi.nlm.nih.gov/16208906/), outside our band. Unlike #07, the question is whether optical gain can give directional, sustained power. The optical pump here was 50 mJ at 2 Hz plus plasma preparation. Pump energy is not EUV energy, and the gain-length product cannot be used as a conversion multiplier.

At two shots/s the target needs 500 J of in-band light per shot at half transport. The main pump supplies only 0.05 J per shot. Test a hypothetical family powered by that pulse alone, excluding any energy supplied by preparation. Even ideal conversion would need 20 kHz. At 1% conversion the requirement is 2 MHz. Reopen only with measured average line power, complete pump and preparation balance, gain saturation, and endurance.

[Input assumptions and accounting](../00-common/README.md) · [Calculation](model.py) · [Results](results.csv) · [Lean check](Check.lean)
