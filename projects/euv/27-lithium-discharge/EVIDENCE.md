# Can a lithium discharge sustain 500 W at the scanner?

**Unverified.** I found experimental support for narrow lithium emission and for a short, bright burst. I found no public run combining 0.76 J in band per pulse, 5–6 kHz sustained operation, a documented compact installation, and 500 W behind the scanner's accepted pupil. The evidence below includes a new reading of a published pulse trace, not a new laboratory test.

[Decision](README.md) · [Measurement protocol](EXPERIMENT.md) · [Pulse analysis](burst.csv) · [5 and 6 kHz requirements](thresholds.csv)

## What was actually measured?

| Source | Evidence | Why it matters |
|---|---|---|
| [Partlo, Fomenkov & Birx, 1999](https://doi.org/10.1117/12.351080) and the team's [calibration and burst report](https://www.photonicsonline.com/doc/euv-135nm-light-generation-using-a-dense-plas-0003) | About 0.76 J in band inferred into 4π for 25 J stored. At 200 Hz a quarter-second burst produced about 152 W into all directions. | The two publications describe the same benchmark. Even an ideal collector could not deliver 500 W from that burst. |
| [Fomenkov et al., sections 3–5](https://paperzz.com/doc/8515498/2-fomenkov-13.5nm-characterization) | A lithium line width of about 0.03 nm, possibly instrument limited, is about 0.22% of 13.5 nm. Subsequent source-size and repetition tests up to 2.5 kHz used argon alone. | Good wavelength evidence. The spectrum and high-rate stability belong to different conditions. |
| [Partlo et al., 2000, abstract](https://doi.org/10.1117/12.390041) · [indexed abstract](https://openalex.org/W1991357593) | Restates 0.38 J into 2π, the hemispheric equivalent of the earlier 0.76 J estimate. A lower-energy design produced a lithium vapor source image under 350 µm FWHM. Potential collectible power was estimated at 6.9 W. | No matching 0.76 J high-rate run or measured scanner output. A small plasma image alone does not establish a compact installation. |
| [Cymer performance and scaling, §§4–5 and 10](https://www.nessengr.com/wp-content/uploads/2017/07/performance2004.pdf) · [journal follow-up, §3.8](https://www.nessengr.com/euv.pdf#page=8) | The 5 kHz burst near 200 W in the summary was xenon. The journal's pulse energies above 200 mJ were tin at low repetition. | The same hardware family can reach the desired rate in bursts. Neither result is lithium evidence at that rate. The authors also report detector disagreement before improved spectral selection. |
| [PLEX lithium star pinch, slides 8–9](https://euvlsymposium.lbl.gov/pdf/2005/poster/1-SO-23%20McGeoch_PLEX%20Poster.pdf#page=8) | The experimental slide reports over 4 mJ/sr/pulse. The separate source-model table lists 20 mJ/sr, 5 kHz, 0.5 s bursts, 20% duty, 625 W into 2π, and 80 W equivalent at intermediate focus during operation. | The 625 W figure is a model specification. The listed duty would turn 80 W into 16 W over elapsed time. The experimental lower bound does not establish an upper limit. |
| [ISTEQ LEUS, 2024 source workshop](https://euvlitho.com/2024/S91.pdf) | A laser-driven rotating lithium alloy source lists 200 kHz, 0.5 mJ **laser** pulses, 0.6% conversion, and 2.3 mW collected into 0.05 sr after debris mitigation. Listed dimensions are 1.5 × 1.0 × 1.5 m. | Strong evidence for a compact high-rate architecture using lithium. Its 100 W laser and quoted efficiency imply about 0.6 W EUV before collection. Its power and pumping method differ from #27. |

The review followed the two original SPIE records and their citations, later Cymer discharge tests, the PLEX program, and recent lithium-alloy reports. [Lithium plasma simulations](https://doi.org/10.1063/1.2227560) can guide discharge design. They supply no lifetime measurement. Unpublished industrial tests and unavailable raw records remain unknown.

## Independent check of the 200 Hz trace

[Figure 3](https://vertassets.blob.core.windows.net/image/9c2d0251/9c2d0251-8249-11d3-9a67-00a0c9c83afb/feature3.jpg) plots **normalized** pulse energies. We located the square markers and measured height in pixels. There are 51 marker positions from 0 to 250 ms inclusive, representing 50 intervals of 5 ms. The pulse count implied by rate times duration is nominally 50. We preserve both endpoints and report both 50-point windows.

| Selection | Variation, population standard deviation / mean |
|---|---:|
| All 51 plotted points | 5.85% |
| First 50 | 5.90% |
| Last 50 | 5.41% |

This is consistent with the team's roughly 6% variation. The plotted minimum is about 0.82 normalized units. The y-axis cannot verify the conversion to joules. A 6% shot-to-shot variation does not imply a 6% error in mean power. The trace does not constrain long-term drifts, hot electrodes, missed shots during sustained runs, or angular wander. At 5 kHz the interval shrinks to 200 µs and at 6 kHz to 167 µs.

**Reproducibility.** The offline calculation uses [marker coordinates](evidence/markers.csv), with file integrity checked by [published.py](published.py). To repeat extraction from a local copy of the linked JPEG, run `python3 evidence/digitize.py /path/to/feature3.jpg > /tmp/markers.csv` with ImageMagick 7 and compare against the checked-in CSV. [The extractor](evidence/digitize.py) checks the source hash. The axes span x = 65–412 pixels and y = 264–34 for 0–1.4 normalized units. It searches within one pixel of each expected x position. Varying the patch from four to five pixels and the grayscale threshold from 60 to 155 gave 5.79–5.85% variation across the full trace. This is a digitization sensitivity check. Only the original team's raw diode readings, spectral response, angular calibration, and timing can validate the absolute yield.

## What would be enough?

Use 90% uptime, 4.5 sr clear out of 5 sr, and 45.7002% onward transmission. These are the [explicit-loss assumptions](model.py). The first two power rows distinguish the user's full 0.76 J question from the design sensitivity case at 0.684 J.

| Quantity | 5 kHz active | 6 kHz active |
|---|---:|---:|
| Modeled interface output if 0.76 J holds | 560 W | 672 W |
| Modeled interface output at 90% yield | 504 W | 604 W |
| Minimum average energy per shot at the interface | 111.11 mJ | 92.59 mJ |
| Minimum average emitted in-band energy, assuming isotropy | 0.679 J | 0.566 J |
| Minimum mean over the actual clear angles, before transmission | 54.03 mJ/sr | 45.02 mJ/sr |
| Fraction of original total needed, assuming isotropy | 89.34% | 74.45% |
| Stored power during a train at 25 J per pulse | 125 kW | 150 kW |
| Pulses per eight hours including stops | 129.6 million | 155.52 million |

Values are rounded. Use [unrounded thresholds](thresholds.csv) for decisions. For angle-dependent transmission, integrate measured energy times throughput over the open angles. The mean per steradian avoids extrapolating a favored viewing direction to the entire sphere. It assumes uniform onward transmission or an independently measured energy-weighted average. Verify bandwidth during the same run.

**The 5 kHz projection is particularly sensitive to calibration.** The original team assigned 69% of photodiode charge to the lithium line. Holding total charge and all other calibration terms fixed, an assignment of 68% instead would reduce the 90%-yield calculation from 503.72 to about 496.42 W. This tests sensitivity. It is not a correction to the published result. [Lean](Check.lean) checks bounds on the two angular thresholds and the calibration example.

**Where to spend first.** Obtain simultaneous calibrated in-band energy, spectrum, and angular distribution as the discharge reaches thermal equilibrium. At 6 kHz the optical requirement is easier, while stored power and shots between maintenance grow 20% relative to 5 kHz. Track source size and motion, mirror transmission, electrode losses, energy recovery, and complete installed dimensions. Count all downtime. The [decision protocol](EXPERIMENT.md) requires delivered energy and sustained usable power on the same apparatus before any prototype commitment.
