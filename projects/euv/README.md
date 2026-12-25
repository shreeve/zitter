# EUV source assessment

**26 of 26 routes assessed.** The goal is 500 W usable in 13.365–13.635 nm at the scanner interface with at most 2% bandwidth. This is a feasibility screen. No route here has demonstrated all three targets in an integrated replacement scanner source.

**No compact candidate qualifies for a 500 W prototype.** Exclude architectures needing a dedicated accelerator facility. A small radiator at the end of a long accelerator or inside a large ring cannot qualify by itself. Count the complete source including the driver, return path, shielding, cooling, and optical delivery. No precise floor-area limit was supplied. #01 and #02 are retained only as power references. #16 is an interface benchmark and still uses a tin plasma.

## Electrically pumped lithium

[Project 26](26-stimulated-lithium/README.md) combines the questions from #07, #16, and #17. **Test collection before building a gain stage.** The electrical discharge and optical gain benchmarks came from different experiments. One small modeled gain tube adds less than 4 W at a hypothetical 4 kHz. An unobstructed 5 sr collector gives a 605 W budget at 50% onward transfer only by sustaining the historical 0.76 J line pulse at 20 times the demonstrated burst rate. Two 10% losses reduce that to 490 W. Neither the duty nor the collection geometry has been demonstrated together.

## Compact conversion routes 21–25

**None clears the full test.** The closest apparent pass disappears when the gas properties are constrained. In [#25](25-moving-ionization-fronts/README.md), an adjustable group delay gives 805 W on paper. Dilute ground-state hydrogen cannot supply the assumed delay. Even with ideal probe conversion and spectral acceptance, the hydrogen model gives at most 353.34 W for a 100 kW optical budget and half transfer. Increasing density shortens the apparatus with little change in ionization energy per probe joule. This is conditional on the probe intensity, no pump-to-probe gain and no energy recovery.

The most informative small experiment is [#23](23-multicolor-harmonics/README.md) for metrology. A spectrometer behind a replica pupil could test whether a two-color driver increases the combined accepted power of three adjacent orders at fixed total input. The production gap remains over three orders of magnitude even in the favorable example. No hardware purchase is recommended for a 500 W prototype.

## Earlier benchmarks

* **#01.** The [KEK simulation](https://www.qst.go.jp/uploaded/attachment/9867.pdf) has headroom but uses over 107 m of undulator sections and gaps alone. An illustrative five-mirror sensitivity test gives 737 W centered and 475 W with a 0.135 nm shift. Measure spectral overlap with the entire optical path under heat load.
* **#02.** Recomputing [Deng's example](https://proceedings.jacow.org/fls2023/papers/tu4p28.pdf) gives 13.494 nm and 1,049 W assuming 1.5 A and 0.11 bunching. At half transfer, 524 W drops to 419 W if 80% lies in band. The margin is smaller than the uncertainty of a first-pass design.
* **#16.** A published [30 W interface result](https://www.ushio.co.jp/en/news/1002/2011-2011/101316.html) and [62 W collector calculation](https://www.ushio.co.jp/jp/technology/lightedge/200803/100357.html) are different evidence. Counting hemisphere output as delivered power would incorrectly qualify a discharge.
* **#14 and #17.** The first shows why matching an index condition alone fails in an absorbing target. The second has reported gain at the exact wavelength. Its operating duty is the barrier.

These are three distinct evidence levels. Published hardware tests establish only their stated observables. Reproducing a design equation establishes arithmetic consistency. Sensitivity cases can rule out a parameter choice or identify a required measurement.

[Shared assumptions, definitions, and reproduction](00-common/README.md) · [Comparison data](summary.csv)

| ID | Route | Decision | Decisive result |
|---|---|---|---|
| 01 | [Free-electron laser](01-free-electron-laser/README.md) | Exclude facility | 107 m of magnets and gaps alone. The 14.4 kW simulation is a power reference. |
| 02 | [Steady-state microbunching](02-steady-state-microbunching/README.md) | Exclude facility | An approximately 100 m class ring provides no demonstrated compact layout. |
| 03 | [Inverse Compton scattering](03-inverse-compton-scattering/README.md) | Stop incoherent baseline | The CO₂ reference focus gives about 65 µW before transfer. It reproduces the incoherent part of #20. |
| 04 | [Dielectric laser accelerator](04-dielectric-laser-accelerator/README.md) | Component only | At 1% conversion and 50% transfer, a 6.66 MeV driver needs about 15 mA of usable current. |
| 05 | [Gas high harmonics](05-gas-high-harmonics/README.md) | Metrology only | The reported 13.5 nm line yields 2.65 µW. Full delivery would need 189 million times that power. |
| 06 | [Solid high harmonics](06-solid-high-harmonics/README.md) | Stop demonstrated spectrum | The cited multi-spot experiment reports 73 nm for harmonic 11. A near-800 nm driver needs harmonic 59 in our window. |
| 07 | [Lithium transitions](07-lithium-transitions/README.md) | Stop 6 mJ baseline | At 50% delivery the reported pulse yield requires 166,667 pulses/s. |
| 08 | [Electron-impact fluorescence](08-electron-impact-fluorescence/README.md) | Metrology only | At 23 µW/mA in band, a linear extrapolation to 500 W needs 21.7 kA even without optical losses. |
| 09 | [Synchrotron bending magnet](09-synchrotron-radiation/README.md) | Stop single port | A 48-point ring sweep tops out near 38 mW delivered through a 10 mrad port. |
| 10 | [Magnetic undulator](10-magnetic-undulator/README.md) | Stop spontaneous baseline | Even all wavelengths together give under 141 W at 0.5 A and 200 periods on fundamental resonance. |
| 11 | [Optical and microwave undulators](11-optical-microwave-undulator/README.md) | Stop pulsed RF baseline | Even 100% conversion of a generous 129 MeV electron budget gives only 193.5 W. |
| 12 | [Smith–Purcell emission](12-smith-purcell/README.md) | Stop low-energy grating | At 6.66 MeV the modeled intensity decay length is just 15 nm. A 100 nm gap retains about 0.13%. |
| 13 | [Resonant transition radiation](13-transition-radiation/README.md) | Stop foil design | A 17 mW calculation at 100 mA peak would need 29,412× more output even at continuous duty and perfect transfer. |
| 14 | [Cherenkov radiation](14-cherenkov/README.md) | Stop bulk foil | Of 92 elements, nine pass the index sign test somewhere in band. The strongest modeled escape ceiling is below 2.6 mW at 100 mA. |
| 15 | [Plasma mirrors](15-plasma-mirror/README.md) | Stop extrapolation | A 30 µJ broadband benchmark misses the band. Even 30 µJ entirely in band would need 33.3 MHz at half transfer. |
| 16 | [Electrical discharge](16-electrical-discharge/README.md) | Hold | A 702 W hemisphere gives 62 W at the interface by ray tracing. A separate tool reported 30 W. |
| 17 | [Stimulated EUV emission](17-stimulated-euv/README.md) | Stop reported duty | Li III gain was reported at 13.5 nm itself. The demonstrated pump repetition was 2 Hz. |
| 18 | [Nanophotonic electron radiation](18-nanophotonic-radiation/README.md) | Hold for yield data | A multilayer test demonstrated EUV enhancement. Its 60 eV design point corresponds to 20.66 nm. |
| 19 | [Holography and coherent combining](19-holographic-combining/README.md) | Component only | A static hologram cannot convert infrared to EUV. With EUV supplied, 90% combining needs about 0.70 nm rms path control for a large array. |
| 20 | [Hybrid electron–laser](20-hybrid-electron-laser/README.md) | Stop baseline | 0.164 W best screened delivery. The apparent 645 W case fails the resonance budget. |
| 21 | [Photon acceleration with a flying focus](21-flying-focus/README.md) | Stop | Even redirecting all 43 µJ of the published estimate into band would demand 130 MW of optical drive at half transfer. |
| 22 | [Cascaded frequency conversion](22-cascaded-conversion/README.md) | Stop | With a 100 kW drive and two favorable doublers, the four remaining stages need 39.8% geometric mean efficiency each. |
| 23 | [Multicolor phase-matched harmonics](23-multicolor-harmonics/README.md) | Metrology only | Three ideal lines fit in band near a 1,593 nm pump. Even granting 10⁻⁶ per line, 100 kW delivers just 0.15 W at half transfer. |
| 24 | [Time-varying optical cavities](24-time-varying-cavities/README.md) | Stop | A 64-fold frequency increase needs 418 successive shifts at a 1% cap and 99.834% photon retention per shift to keep half. |
| 25 | [Swept planar ionization front](25-moving-ionization-fronts/README.md) | Stop hydrogen baseline | The 805 W trial requires unrealistic gas dispersion. The linear hydrogen model caps delivery at 353.34 W for 100 kW input, half transfer and no probe gain. |
| 26 | [Electrically pumped, stimulated lithium EUV](26-stimulated-lithium/README.md) | Test collection first | At fixed 0.76 J line yield, adding 0.03 sr of collection beats one modeled gain tube. Sustained 4 kHz operation remains unverified. |

Review order, with the completed hybrid study first

20 → 01 → 02 → 16 → 07 → 10 → 11 → 03 → 05 → 15 → 17 → 08 → 13 → 12 → 18 → 14 → 06 → 09 → 04 → 19 → 21 → 22 → 23 → 24 → 25 → 26

## What to measure before funding

Require synchronized measurements of spectral power and angular distribution at the intermediate focus over an operating shift, including interruptions. Integrate the accepted part of each spectrum, compare with a calibrated power meter, and record the bandwidth convention, spatial coherence, dose variation, power consumption, and collector degradation. Reject peak-only data, and report footprint including beam handling and energy recovery. An inline optic that changes wavefront shape can make power more useful, but cannot create photons.

## Scope of the checks

All 26 folders contain calculations or a model and local Lean checks. The two facility benchmarks add longer sensitivity studies. The early stops use deliberately simple necessary conditions, and some check only a unit conversion or numerical inequality. No comprehensive plant design, standalone novelty claim, or experimental validation follows from these checks. The projects overlap, particularly #03 with #20 and #07 with #17, as well as #05 with #23 and #21 with #25. Distinct engineering questions justify separate files.

Run the [replay instructions](00-common/README.md) to verify the results. See [the audit summary](VALIDATION.md) for independent comparisons and the scope of the tests.
