# Common test

One scanner must receive at least **500 W average** in a 2% full wavelength interval centered at 13.5 nm, from 13.365 to 13.635 nm. At center that takes about 3.398 × 10¹⁹ photons/s. A narrower line elsewhere fails. Integrating this window with ideal rejection gives a favorable power test. Passing it leaves out-of-band leakage, spectral width, radiance, pupil fill, coherence management, dose stability, debris, downtime, wall power, and economics to demonstrate. A dedicated accelerator facility is excluded. Judge compactness by the complete installation. No fixed floor area was supplied.

For each route identify the plane of the quoted power. Multiply average source power by the fraction in band and then by transport into accepted rays. Unless specified, 50% downstream transport is an illustrative assumption. Isotropic, directional, and already collected powers are different. Efficiencies reported per hemisphere already include the associated angular restriction. Never treat peak power or a pulse yield as an average. The [SPIE requirements discussion](https://www.spiedigitallibrary.org/samples/PM149.pdf) explains the intermediate focus and étendue. [ASML's milestone account](https://investor.asml.com/annual-reports/2025/strategy-and-stories) distinguishes demonstrations from deployed tools.

Each local README identifies measured evidence, design studies, and assumptions. A budget pass means only that a scenario clears this arithmetic. Stop decisions apply to stated routes. Component studies require a host emitter. Shared code uses SI unless column names specify otherwise. These stand-alone experiments are separate from the Zitter library, theorem index, and paper. Lean checks conditional algebra and rational arithmetic. Its kernel does not attest to physical inputs, transcriptions, floating-point integrals, or economic assumptions.

The NumPy and SciPy pins support the hybrid calculation. Its original standalone archive is kept in that project, with live files linked to these common dependencies. The other screens use the Python standard library. The runner also compares the [project index](../README.md) with [summary.csv](../summary.csv), so keep the numerical findings and evidence labels identical in both.

## Spectral and power accounting

For a resolved line in any project the bandwidth criterion is a maximum 2% full width at half maximum (0.270 nm). Count only energy inside the fixed wavelength window even when FWHM passes. A set of unresolved or disjoint lines needs the transmitted spectrum measured as a whole. A center-frequency calculation alone cannot qualify a source. Count all optical inputs, including probe and pump, before wall-plug losses.

For laser-driven cases with half transfer, 1 kW, 10 kW and 100 kW optical input would require 100%, 10% and 1% in-band source efficiency respectively. The 100 kW sensitivity case grants substantial power without claiming that its driver, cooling and delivery system would fit in a compact installation. It is neither a requirement nor an absolute limit.

[Project 27](../27-lithium-discharge/README.md) counts the light after the pupil and tracks the capacitor and charger separately. The shared discharge yield in #26 and #27 is an inferred 4π total. The independent reference measurements in #07 and #17 cannot be substituted into that budget.

## Reproduction

Run from the repository root with the pinned Lean toolchain installed and a Python environment containing the packages in [requirements.txt](requirements.txt). The recorded replay used Python 3.14.7. The verification script works in a temporary directory and does not overwrite the recorded results.

    python3 -B projects/euv/00-common/verify.py

On the shared Mac use the Ripsaw wrapper around the command, with an absolute interpreter path if needed. To run an individual case, enter its directory and run `python3 -B model.py` and `lean Check.lean`. #01 and #02 also include gain.py and radiator.py respectively. #20 uses its own run.sh. #26 and #27 run validate.py after model.py. In #27 also run published.py before validate.py to regenerate the [burst and rate checks](../27-lithium-discharge/EVIDENCE.md) from the recorded marker coordinates. The [#27 spectrum reader](../27-lithium-discharge/EXPERIMENT.md) is a separate command with measured inputs. The toolchain matches the Zitter root pin.

The [92-element table](factors.csv) contains interpolated optical factors derived from the [CXRO data](https://henke.lbl.gov/optical_constants/asf.html), for use in #06, #14, #23, and #24. [henke.py](henke.py) regenerates it from an archived sf.tar.gz or downloads the file and checks the pinned SHA-256 before reading. Use `python3 -B henke.py` inside 00-common. No network access is needed for the normal replay. Within each interval we linearly interpolate f₁ and f₂ in photon energy. Their ratio is monotone or constant when f₂ is positive, so extrema use endpoints and table knots. Near-edge uncertainties are not modeled.

[All 27 studies](../README.md) · [Validation](../VALIDATION.md)
