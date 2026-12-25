# 25 · Swept planar ionization front

[All 27 studies](../README.md) · Model · The apparent 805 W solution requires more group delay than the modeled gas provides. See [#21](../21-flying-focus/README.md) for a different geometry.

**Stop hydrogen baseline.** The 805 W trial requires unrealistic gas dispersion. The linear hydrogen model caps delivery at 353.34 W for 100 kW input, half transfer and no probe gain.

Use a timed line of transverse pumps to sweep a planar boundary down the beam axis. A moving illumination pattern may outrun light while each pump obeys causality. The probe starts ahead of the boundary. This tests a single crossing, distinct from riding a gradient in [#21](../21-flying-focus/README.md). See [Savage et al.](https://www.seas.ucla.edu/plasma/journals_files/files/journals/1993_Savage.pdf), [demonstrated front control](https://doi.org/10.1103/PhysRevLett.120.225001) and [superluminal front theory](https://www.mdpi.com/2073-8994/16/1/112). These references motivate the kinematics. They do not supply the proposed EUV output.

## Solve for speed and bandwidth

Let b = c / front speed, x = 800 nm / output wavelength, p = N / Ncrit at 800 nm. The incident phase and group indices are n and ng. Matching phase along t = bz/c conserves ck − bω. Cold plasma dispersion on the forward transmitted branch then gives

    sqrt(x² − p) − bx = n − b
    1 − b = [(n − 1) + p / (x + sqrt(x² − p))] / (x − 1).

This numerically stable inverse is evaluated at both band edges. Timing span is the entire allowed variation of launch delay across the calculated length, one variable at a time. Differentiation at fixed front speed gives the output fractional frequency width divided by the input fractional width as (ng − b) / [x(x / sqrt(x² − p) − b)]. We apply it to a 30 fs transform-limited Gaussian using a 0.441 time-bandwidth product. This only estimates local FWHM. It omits front curvature, density noise, plasma formation dynamics and conversion into other modes.

## What buys a compact interaction?

The distance to sweep one incident FWHM is L = cτ / (ng − b). Use a square pulse of duration τ for energy accounting. The index offsets in the table are sensitivity inputs linear in number density, with no claim of accurate dispersion for a specific gas. The reference density is 10¹⁹ cm⁻³. The unity-index approximation gives 10.82 m there. Setting both index offsets to 0.00004 gives 0.217 m. A real design needs separately measured phase and group delays. Either length excludes pumps, vacuum and cooling.

Consider a fresh, fully ionized atomic hydrogen column, one electron per atom, with [13.5984 eV ionization energy](https://physics.nist.gov/cgi-bin/Ionization/atom.php?element=H). Assume no energy recovery and a probe intensity of 10¹⁴ W/cm², a trial value on the scale of #21. Pre-ionization by the probe could invalidate this operating point. For a common transverse area the ionization cost per witness joule is

    R = N L Eion / (I τ) = N c Eion / [I (ng − b)].

**Area and pulse duration cancel.** In the dilute limit 1 − b and ng − 1 are both proportional to density. Raising density shortens the column but leaves R almost unchanged. At the 0.00004 reference offsets R ≈ 157. At 50% delivery even perfect conversion of the incident probe energy to in-band light would require over 158 kW in probe plus ionization energy. Lean checks this implication given an ionization cost of at least 157 times the probe energy. At 100 kW total, the in-band energy would have to exceed the witness energy by a factor of 1.58 or more, drawing on the pump. Any extra energy must be charged to the budget. A pump spent entirely on ionization could supply none of it. A larger group delay can lower the requirement, as the last rows illustrate.

## A testable tradeoff

At fixed phase index, density, intensity and duration, the same group delay that reduces R broadens the spectrum. The local fractional FWHM B scales with ng − b. Hence **R × B is independent of group delay**. Lean verifies the cancellation and the conditional lower bound. In the 30 fs reference case the computed product is 1.8514. If the unfiltered line must be at most 2% wide, the ionization cost is at least 92.5 J per joule of incident probe energy. The 8 × 10⁻⁵ group offset in the first table lowers the cost to 80 but broadens the line to 2.31%.

[Tradeoff grid](tradeoff.csv) instead solves for the group index that would produce each width at a phase offset of 0.00004. We approximate the emerging spectrum as a centered Gaussian in wavelength and count only the fraction within the window. Assume a 100 kW combined optical budget, 50% transfer and forward-mode energy equal to the incident witness energy. At 2% width, 76.1% passes. With perfect use of the ionizing pump, the 30 fs case delivers 407 W. At 60 fs the arithmetic reaches 805 W, but requires a group offset near 0.000140, a 12.7 cm sweep, and at least 62% forward energy conversion. At 25% pump utilization this example falls to 204 W for unit conversion. No gas, driver or front has been established with this combination of properties. Group and phase indices cannot be freely chosen in real matter. These examples do not establish a general maximum, especially if broader lines can be filtered.

## Does the 805 W example survive a material check?

**No for dilute ground-state atomic hydrogen in linear response.** Use the [static polarizability of 4.5 Bohr radii cubed](https://arxiv.org/pdf/1302.1739) and round the [longest ground-state electric-dipole transition](https://physics.nist.gov/PhysRefData/Handbook/Tables/hydrogentable3_a.htm) up to 121.6 nm. Model the neutral refractivity by a positive sum of undamped electric-dipole oscillators. Neglect collisions, local-field corrections and strong-field nonlinear response. This is a check on the initial unperturbed gas.

* In the dilute approximation, the static offset is D = 2π N × 4.5 a₀³. Each oscillator contributes its static weight multiplied by 1/(1−q), where q is the squared ratio of resonance wavelength to probe wavelength.
* Applying ng = n + ω dn/dω gives the group multiplier (1+q)/(1−q)². Both multipliers increase up to q = (121.6/800)². Using that value for every oscillator overestimates both offsets. It maximizes ng − b in the speed equation and hence minimizes the required column.
* At 10¹⁹ cm⁻³, the [group offset bound](hydrogen.csv) is **0.00004492**, under a third of the 60 fs example's requirement. Across the three sampled densities even these favorable indices require over 140.508 ionization joules per witness joule. Rounding that cost down to 140.5 would give a weaker 353.36 W bound. At 100 kW optical input, half transfer, full spectral acceptance and no energy gain from pump to witness, **at most 353.34 W** reaches the interface. Lean checks the rounded budget implication and the group-to-phase multiplier at the limiting resonance. The oscillator model and numerical evaluation remain assumptions.

A stronger probe could improve this budget but might ionize the gas before the moving front arrives. An independently driven gain medium, nonlinear dispersion or reuse of ionization energy would need its own accounting. The 100 kW case is a sensitivity test. It does not define compactness or rule out all larger drivers.

Reopen with a calibrated measurement of in-band energy per total incident joule, separately recording probe-only ionization, the moving pattern's delay and the transmitted spectrum. The calculation establishes a speed condition and conditional budget. It does not predict the forward-mode amplitude or certify 500 W.

[Input assumptions and accounting](../00-common/README.md) · [Calculation](model.py) · [Results](results.csv) · [Lean check](Check.lean)
