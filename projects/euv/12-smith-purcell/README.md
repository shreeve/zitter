# 12 · Smith–Purcell emission

[All 27 studies](../README.md) · Model · Measure coupling with real beam clearance. [#18](../18-nanophotonic-radiation/README.md) tests an alternative multilayer radiator.

**Stop low-energy grating.** At 6.66 MeV the modeled intensity decay length is just 15 nm. A 100 nm gap retains about 0.13%.

Use the [Smith–Purcell beam-height law, Eq. 2](https://epaper.kek.jp/f06/PAPERS/TUPPH039.PDF). In the favorable emission plane the intensity scale is βγλ/(4π). Relative power is exp(−gap/scale). At 90° first order the period is βλ. Going to higher grating order changes the pitch demand but does not change the decay length at fixed output wavelength.

The 100 nm separation is an illustrative pencil-beam offset. At 6.66 MeV, even the 50% coupling gap is only about 10.4 nm. The 4 µm rms beam in #20 cannot pass with that clearance as a whole. The table includes much higher energy as an escape at the expense of accelerator scale. No zero-gap absolute emission law is assumed. Lean checks only the downstream power needed if the retention is at most 0.14%.

[Input assumptions and accounting](../00-common/README.md) · [Calculation](model.py) · [Results](results.csv) · [Lean check](Check.lean)
