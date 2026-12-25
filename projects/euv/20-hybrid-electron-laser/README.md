# 20 · Hybrid electron–laser radiator

[All 27 studies](../README.md) · Model · Use [#03](../03-inverse-compton-scattering/README.md) as the independent baseline. The high-gain facility in [#01](../01-free-electron-laser/README.md) is excluded from the compact shortlist.

**Decision — stop this configuration before hardware procurement.** The considered architecture is a single-pass, low-gain inverse Thomson radiator. A counterpropagating laser drives electrons whose longitudinal density is already modulated at the required pitch. This is a desktop calculation. Nothing was built or measured. It does not rule out a high-gain FEL, tapered interaction or a storage ring. The earlier suggestion that this subsystem was a strong candidate for production power was too optimistic.

## What would constitute success?

The requested output is at least 500 W usable near 13.5 nm with at most 2% bandwidth. We integrate only wavelengths from 13.365 to 13.635 nm. We allow an ideal filter and count all angles contributing in that band before a hypothetical 50% end-to-end optical transmission. This is generous. Neither the output spectrum's FWHM nor the scanner's actual angular acceptance, illumination uniformity, pulse-to-pulse phase, lifetime or electrical efficiency was qualified. At band center the target requires 3.398 × 10¹⁹ photons/s. No design tested meets all three requirements.

## Candidate architecture and evidence

A synchronized electron injector feeds a laser modulator and a dispersive section to form microscopic bunches. A short drift into a focused optical cavity brings them into head-on collision with a laser pulse. A separator would route the electrons away from the EUV output. We give the design an ideal electron source and bunching at the interaction. Beam recovery downstream cannot restore energy or phase during the collision. The calculations specify only this interaction region, with no validated footprint for an accelerator, optical system or facility.

* [The EPAC 2008 proposal](https://proceedings.jacow.org/e08/papers/tupp155.pdf) already combines a pre-bunched beam and CO₂ laser for this wavelength. This work does not establish novelty. [Curatolo et al.](https://arxiv.org/abs/1705.07740) discuss inverse Compton bandwidth and phase space. [Savchenko et al.](https://agenda.infn.it/event/39892/contributions/238466/attachments/2929872/5144658/0909SavchenkoOral.pdf) discuss coherent scattering form factors. The derivation in [the calculation note](MODEL.md) is our simplified screen.
* [Lu et al.](https://opg.optica.org/ol/abstract.cfm?uri=ol-49-23-6884) reported 710 kW of stored optical power. We assume 710 kW circulating at the collision, at either wavelength. This extrapolates well beyond the cited result, especially for a 10.6 µm CO₂ pulse train. The optical power is neither wall input nor EUV output.
* [Cornell's injector study](https://impact.ornl.gov/en/publications/demonstration-of-low-emittance-in-the-cornell-energy-recovery-lin/) measured 77 pC bunches around 8 MeV, about 3 ps long, with roughly 0.001 fractional rms momentum spread. Their reported 90% emittances are distinct from our assumed round rms normalized emittance of 0.30 µm. We adopt these scales for a thought experiment at 100 MHz, 7.7 mA. This joint operating point with nanometre bunching is hypothetical.

## Results

| Quantity | Near infrared | CO₂ |
|---|---:|---:|
| Laser wavelength | 1,030 nm | 10,600 nm |
| Resonant kinetic energy | 1.750 MeV | 6.658 MeV |
| Required spatial pitch at common lab time | 13.325 nm | 13.483 nm |
| Screened geometries | 448 | 174 |
| Best grid laser waist / electron rms size | 15 / 7 µm | 50 / 4 µm |
| Best grid laser rms duration | 3 ps | 3 ps |
| In-band source power without coherent enhancement | 38.8 µW | 64.8 µW |
| In-band source power with perfect bunching | 83.0 mW | 328.7 mW |
| Delivered at 50%, perfect bunching | **41.5 mW** | **164.4 mW** |
| Delivered at 50%, bunching amplitude 0.10 | 0.434 mW | 1.676 mW |
| Conservative continuous bound at the source, baseline model | 0.175 W | 0.517 W |

The best grid estimate is roughly 3,042 times short of 500 W delivered. The continuous bounds apply across allowed waist sizes and pulse durations with the stated 3 ps electron beam, power, charge, emittance and spectral assumptions. Even perfect optical transmission leaves the larger bound nearly 1,000 times short. These conditional bounds do not apply to different source physics or to the shorter bunches below.

### Why the losses are so large

Electrons spread across the beam add in phase only in a small cone. Electrons spread along the beam add in phase only within a narrow frequency interval. Giving the beam a narrower waist helps the concentration of light but shortens the distance over which the beams stay focused. Increasing the pulse duration helps spectral coherence but enlarges the required overlap region. The reduced model bounds this competition by the function t/(1+t²) where t is laser duration divided by electron duration. It peaks when the durations match.

At fixed circulating average power, beam sizes and charge per bunch, a fivefold repetition rate gives five times as many collisions, each with one fifth the laser energy. This yields no increase in average power in the linear model. It can relieve the electron energy burden, so increasing current and increasing light production are separate questions.

### The deceptive 645 W result

We also shortened the electron bunch and reduced emittance. With assumed 30 fs rms duration, 0.03 µm normalized rms emittance, about 1,024 A peak current, perfect bunching and a 1,030 nm laser, the frozen model printed 645 W delivered. At the original emittance the estimate was only 52.9 W. The higher figure violates an independent consistency requirement.

At 7.7 mA, 500 W delivered through 50% optics requires at least 128 keV of energy transferred per incoming electron on average. The full on-axis kinetic energy range compatible with the output band at 1,030 nm is 22.0 keV, or 33.0 keV even allowing the pump frequency to track across ±0.5%. Thus a model maintaining a resonant electron throughout an unpowered single pass cannot sustain this output. The corresponding CO₂ ranges are 71.5 and 107.3 keV. With the extra pump allowance, the minimum currents from energy accounting alone are 29.9 mA and 9.31 mA respectively. Meeting those current floors would still leave the coherence problem. See [energy.csv](energy.csv).

This second test assumes on-axis resonance is maintained, one pump photon is converted per EUV photon, no in-pass reacceleration, and the specified transmission. It cannot be applied to an arbitrary broadband off-axis emitter. A self-consistent model would have to track evolving electron energies, trajectory, phase and emitted fields before asserting high extraction.

## Spending decision

Do not commission a 500 W prototype on these numbers. Energy-recovery FELs serve as facility-scale power benchmarks. [NIST's xLight announcement](https://www.nist.gov/news-events/news/2026/06/department-commerce-announces-finalization-chips-incentives-xlight-support) describes a funded prototype program. It does not establish a commercial output.

For a partner lab already operating suitable equipment, the smaller question is whether bunching survives into a sufficiently bright, usable optical mode. At the best CO₂ grid point, even 1 mW delivered would require a bunching amplitude of at least 0.0767 in this optimistic model. Before any purchase, obtain measured phase-space and cavity parameters and recompute the threshold. Compare modulator on and off at identical charge and light power, measure spectral power against angle, and vary bunch charge while checking focus and pulse duration. An intensity increase alone does not prove phase locking. This is a different metrology objective and cannot be counted as achieving the requested output.

## Reproduction and scope

Use the pinned Lean toolchain and Python with the listed packages. Run `sh run.sh` here, with PYTHON set to the environment's Python executable if needed. The recorded run used Python 3.14.7. [model.py](model.py) produces [cases](cases.csv) and the [622-point screen](screen.csv). [stress.py](stress.py) runs a second integral check, verifies the physical coefficients numerically, explores [shorter bunches](stress.csv) and writes the energy table. The two integration methods agreed within 10⁻⁶ on four cases. They check the same model. [Bounds.lean](Bounds.lean) and [verify.log](verify.log) contain seven Lean 4 results and their axiom lists. The proof checks algebraic deductions over rational inputs. The physical reduction, numerical quadrature and estimates of achievable parameters remain outside Lean.
