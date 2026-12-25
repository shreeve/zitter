# 19 · Holography and coherent combining

[All 27 studies](../README.md) · Component · Check the host source first. Even lossless combining leaves the per-emitter requirement in [#05](../05-gas-high-harmonics/README.md).

**Component only.** A static hologram cannot convert infrared to EUV. With EUV supplied, 90% combining needs about 0.70 nm rms path control for a large array.

[Berkeley's beam-shaping study](https://escholarship.org/uc/item/7893435k) addresses spatial uniformity and coherence of an existing EUV beam. A stationary linear element preserves frequency. Use as a possible illuminator for #01 or #02. Suppressing speckle is a different objective from summing phase-locked fields into a single mode.

For the separate combining calculation assume equal independent Gaussian phase errors with rms 2πσ/λ and otherwise matched emitters. Expected fractional power in the ideal sum mode is 1/N + (1−1/N)exp[−(2πσ/λ)²]. Total power never exceeds incident energy. The CSV uses 1 W per emitter, 50% transfer, and no array overhead. Confirm actual angular acceptance, contamination resistance, speckle, and heat absorption before specifying a real hologram.

[Input assumptions and accounting](../00-common/README.md) · [Calculation](model.py) · [Results](results.csv) · [Lean check](Check.lean)
