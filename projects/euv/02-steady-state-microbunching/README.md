# 02 · Steady-state microbunching

[All 27 studies](../README.md) · Design · Determine how much of the computed radiator power is in the accepted band before comparing it with [#01](../01-free-electron-laser/README.md).

**Exclude facility.** The ring, injector, and supporting equipment place this design outside the compact replacement shortlist. The 3.2 m radiator is only one subsystem.

The 1 kW in-band design target leaves no margin at 50% transfer.

[Deng's Tsinghua design](https://indico.ihep.ac.cn/event/17563/contributions/115710/attachments/62599/72343/deng.pdf#page=21) targets at least 1 kW in band. [The proof-of-principle experiment](https://www.nature.com/articles/s41586-021-03203-0) establishes the mechanism. It does not demonstrate that target. The [2.5 kW, 160 m ring calculation](https://arxiv.org/abs/2110.08987) uses a distinct angular-dispersion scheme and is excluded from the baseline.

Use the 1 kW floor as an ideal operating point and assume independent Gaussian longitudinal position jitter *within* bunches. At 13.5 nm its additional coherent power factor is exp[−(2πσ/λ)²]. Common motion of the whole bunch does not produce this penalty. At 70% transfer and full duty the extra rms spread budget is 1.25 nm. At 50% transfer any further loss misses 500 W. The sensitivity sweep includes hypothetical source headroom. Demand a sustained spectrum and phase-space measurement at the radiator, including turn-to-turn evolution, before sizing a ring.

[Input assumptions and accounting](../00-common/README.md) · [Calculation](model.py) · [Results](results.csv) · [Lean check](Check.lean)

## Recalculation from radiator parameters

[Radiator model](radiator.py) · [1,200 scenarios](radiator.csv)

Separately, [Deng, FLS 2023, Eq. 4 and Table 2](https://proceedings.jacow.org/fls2023/papers/tu4p28.pdf) specifies an 800 MeV ring with a 270 nm modulation laser, 1.5 A coasting current, bunching amplitude 0.11 at harmonic 20 of the laser, 10 µm transverse rms size, and a 3.2 m, 1.15 T planar radiator with 2 cm period. This is the **fundamental of the radiator**. Substituting H = 20 into the radiator harmonic term would count the harmonic conversion twice. Use the authors' tabulated bunching factor directly. Do not multiply by a second factor for the nominal bunch length.

Using K = 0.934 B[T] λu[cm], the calculated line center is 13.494 nm. We obtain 1,048.6 W from the published inputs before applying acceptance. The reported scale is 1 kW. Agreement is a formula check, not validation of the assumed bunching. At full fill, half transport, and perfect spectral acceptance this gives **524.3 W**. At 80% band acceptance it gives **419.4 W**. The latter case needs 1.638 A with other parameters fixed. The paper's ring circumference is of order 100 m. The complete ring determines the footprint.

At the nominal 1.5 A and ideal in-band placement, bunching must stay above 0.10742 for half transfer. Independent additional longitudinal spread has only **0.468 nm rms** of headroom. This estimate is sensitive to rounded design values. It is a useful experimental tolerance target, not evidence anyone has achieved it. The extra Lean check uses an outward-rounded 1,049 W in the reference configuration to exclude retention ≤47.6%.
