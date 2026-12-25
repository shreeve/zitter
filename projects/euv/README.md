# Compact 13.5 nm light sources

**27 studies reviewed. No compact source qualifies for a 500 W prototype.** The target is 500 W averaged over elapsed time at one scanner's intermediate focus, inside 13.365–13.635 nm, with at most 2% spectral width. Count the entire installation, including power, cooling, shielding, vacuum, and light delivery. Facility-scale machines are excluded.

## First measurement to fund

[**#27 · High-repetition lithium discharge**](27-lithium-discharge/README.md) would replace the tin droplets and drive lasers with electrical flashes in lithium. Its [measured emission line](27-lithium-discharge/ENGINEERING.md#why-this-particular-wavelength) near 13.5 nm was about one ninth the width of the allowed band. The [original team](https://www.photonicsonline.com/doc/euv-135nm-light-generation-using-a-dense-plas-0003) estimated 0.76 J per flash in all directions and ran a 200 Hz burst for a quarter of a second. The [later tests at 2.5 kHz](27-lithium-discharge/EVIDENCE.md) used argon.

**First, measure how much light reaches the collector as the source heats up.** The model assumes 90% of the original yield, 90% uptime, and the [same optical losses](27-lithium-discharge/ENGINEERING.md#follow-one-pulse) at each rate.

| Active rate | Modeled power at scanner | What matters |
|---|---:|---|
| 4 kHz | 403 W | The idealized 605 W estimate falls short once losses are included. |
| 5 kHz | 504 W | A further 1% loss drops delivery below 500 W. |
| 6 kHz | 604 W | More optical margin, with about 142 kW average charger input before cooling and other equipment. |

At 6 kHz the assumed optics require about **203 mJ per flash** in the open directions to deliver **93 mJ** at the scanner. Confirm both on the same device over a full shift. A hypothetical 100 kW charger limit at 95% efficiency would cap delivery below 427 W with the reported energy recovery and modeled pulse yield.

[Engineering guide](27-lithium-discharge/ENGINEERING.md) · [Offline calculator](27-lithium-discharge/explore.html) · [Data audit](27-lithium-discharge/EVIDENCE.md) · [Test plan](27-lithium-discharge/EXPERIMENT.md) · [Exact thresholds](27-lithium-discharge/thresholds.csv) · [Electrical limits](27-lithium-discharge/limits.csv) · [Lean checks](27-lithium-discharge/Check.lean)

## All 27 studies

The count includes related studies, components, and benchmarks. **Experiment** means the cited starting point was measured. Scaled outputs remain calculations. **Stop** applies to the stated configuration. **Metrology** identifies a lower-power application.

| ID | Project | Evidence | Decision | Decisive result |
|---|---|---|---|---|
| 01 | [Free-electron laser](01-free-electron-laser/README.md) | Simulation | Exclude facility | 14.4 kW simulated. The undulator line alone spans 107 m. |
| 02 | [Steady-state microbunching](02-steady-state-microbunching/README.md) | Design | Exclude facility | 524 W modeled at half transfer, falling to 419 W at 80% in band. The ring is about 100 m. |
| 03 | [Inverse Compton scattering](03-inverse-compton-scattering/README.md) | Model | Stop | The CO₂ reference gives 65 µW before optics. |
| 04 | [Dielectric laser accelerator](04-dielectric-laser-accelerator/README.md) | Component | Component only | At 1% conversion and half transfer, a 6.66 MeV injector must deliver 15 mA. |
| 05 | [Gas high harmonics](05-gas-high-harmonics/README.md) | Experiment | Metrology | The measured in-band flux corresponds to 2.65 µW at the source. |
| 06 | [Solid high harmonics](06-solid-high-harmonics/README.md) | Experiment | Stop | The cited array reached 73 nm. An 800 nm drive needs order 59 here. |
| 07 | [Lithium transitions](07-lithium-transitions/README.md) | Experiment | Stop 6 mJ case | At 6 mJ per pulse and half transfer, 166,667 shots/s are required. |
| 08 | [Electron-impact fluorescence](08-electron-impact-fluorescence/README.md) | Experiment | Metrology | At 23 µW/mA, even perfect transfer would require 21.7 kA. |
| 09 | [Synchrotron bending magnet](09-synchrotron-radiation/README.md) | Model | Stop | The best modeled 10 mrad port delivers 38 mW at 0.5 A. |
| 10 | [Magnetic undulator](10-magnetic-undulator/README.md) | Model | Stop | At 0.5 A and 200 periods, even the all-wavelength total is below 141 W. |
| 11 | [Optical and microwave undulators](11-optical-microwave-undulator/README.md) | Design | Stop | The baseline pulsed beam supplies only 193.5 W before conversion. |
| 12 | [Smith–Purcell emission](12-smith-purcell/README.md) | Model | Stop | A 100 nm gap retains about 0.13% at 6.66 MeV. |
| 13 | [Resonant transition radiation](13-transition-radiation/README.md) | Model | Stop | The six-foil prediction is 17 mW at 100 mA peak. |
| 14 | [Cherenkov radiation](14-cherenkov/README.md) | Model | Stop | Nine of 92 elements pass the index test. The best modeled ceiling is below 2.6 mW at 100 mA. |
| 15 | [Plasma mirrors](15-plasma-mirror/README.md) | Experiment | Stop | The reported 30 µJ covers 17–80 nm, outside the target band. |
| 16 | [Electrical discharge](16-electrical-discharge/README.md) | Experiment | Benchmark | Tin discharge reached 30 W at intermediate focus. A separate 62 W result is simulated. |
| 17 | [Stimulated EUV emission](17-stimulated-euv/README.md) | Experiment | Stop 2 Hz case | Li III gain at 13.5 nm used an optical pump at 2 Hz. |
| 18 | [Nanophotonic electron radiation](18-nanophotonic-radiation/README.md) | Experiment | Need yield data | The cited enhancement study targeted 20.66 nm. Absolute in-band yield is missing. |
| 19 | [Holography and coherent combining](19-holographic-combining/README.md) | Component | Component only | Combining existing EUV at 90% efficiency needs about 0.70 nm rms path control in a large array. |
| 20 | [Hybrid electron–laser](20-hybrid-electron-laser/README.md) | Model | Stop | Perfect bunching gives 0.164 W on the reference grid. A 645 W extrapolation fails energy accounting. |
| 21 | [Photon acceleration with a flying focus](21-flying-focus/README.md) | Simulation | Stop | Even putting all 43 µJ in band would need 130 MW of drive at half transfer. |
| 22 | [Cascaded frequency conversion](22-cascaded-conversion/README.md) | Model | Stop | Four more stages need a 39.8% geometric mean efficiency at 100 kW input. |
| 23 | [Multicolor phase-matched harmonics](23-multicolor-harmonics/README.md) | Model | Metrology | Three orders fit. At 10⁻⁶ per order, 100 kW gives 0.15 W at half transfer. |
| 24 | [Time-varying optical cavities](24-time-varying-cavities/README.md) | Model | Stop | A 64-fold shift requires 418 steps at a 1% cap and 99.834% retention per step to keep half. |
| 25 | [Swept planar ionization front](25-moving-ionization-fronts/README.md) | Model | Stop hydrogen case | At 100 kW, half transfer, and no probe gain, the dilute hydrogen model caps delivery at 353.34 W. |
| 26 | [Electrically pumped, stimulated lithium EUV](26-stimulated-lithium/README.md) | Model | Test collection | At fixed 0.76 J yield, 0.03 sr of extra collection beats one modeled gain tube. |
| 27 | [High-repetition lithium discharge](27-lithium-discharge/README.md) | Model | Measure first | Modeled delivery is 504 W at 5 kHz and 604 W at 6 kHz. Sustained lithium yield remains unverified. |

[Comparison CSV](summary.csv) · [Shared assumptions and replay](00-common/README.md) · [Validation scope](VALIDATION.md) · [Replay log](00-common/verified.txt)
