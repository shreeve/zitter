# 26 · Electrically pumped, stimulated lithium EUV

[All 27 studies](../README.md) · Model · The 605 W case depends on sustained yield and optical access. [#27](../27-lithium-discharge/README.md) tests both against losses and power limits.

**Stop the combined prototype. Test collection first.** Lithium can emit at the correct wavelength. The experiments that establish pulse yield and optical amplification used different pumps, geometries, and time scales. The evidence does not establish an electrically pumped 500 W laser.

A useful design comparison emerges even under very generous assumptions. At fixed 0.76 J line yield, an increase in effective collection from 0.38 to 0.41 steradians beats the modeled gain of adding one 0.3 mm diameter amplifier at unchanged downstream efficiency. The main uncertainty is how much light a compact discharge can keep delivering into a real collector.

## Evidence behind the calculation

| Evidence | What it establishes | What it leaves open |
|---|---|---|
| [Lithium dense plasma focus, Part II](https://www.photonicsonline.com/doc/euv-135nm-light-generation-using-a-dense-plas-0003), sections on calibration, repetition, and optics | 25 J stored per discharge. The authors inferred 0.76 J in the 13.5 nm line into 4π by calibrated photodiode and spectral corrections. The 200 Hz test lasted 0.25 s with 6% pulse variation. A 0.38 sr optic was proposed. | 152 W during the burst was all-direction power. The spectrum, stability, and average output at 4 kHz remain unverified. The team's grating efficiency approximation and angular extrapolation need retesting. |
| [2024 EUV Source Workshop, slides 6 and 17](https://euvlitho.com/2024/S5.pdf) | The high-energy design had position instability and electrode erosion. The follow-up [source-size study](https://paperzz.com/doc/8515498/2-fomenkov-13.5nm-characterization) used argon alone in its repetition tests up to 2,500 Hz. Cold lithium can reabsorb the line. | The 0.76 J pulse cannot be attributed to the improved stability or repetition rate. The [6 mJ capillary](../07-lithium-transitions/README.md) was yet another source. |
| [Korobkin et al., PRL](https://doi.org/10.1103/PhysRevLett.77.5206), [abstract with gain value](https://openalex.org/W2012206460) | Reported gain-length product about 5.5 at 13.5 nm in a 5 mm long, 0.3 mm diameter LiF capillary. The pump was 50 mJ, 250 fs UV at 2 Hz with separate preparation. | No absolute electrically stimulated pulse yield follows. [Recombination modeling](https://pubmed.ncbi.nlm.nih.gov/15169108/) highlights sensitivity to electron distributions and spatial variation. |
| [5 sr collector measurements](https://www.euvlitho.com/2010/P23.pdf) | 660 mm diameter collector for a tin laser plasma, with measured angle-dependent coating performance. | Electrode clearance, debris filters, source wander, angular acceptance, and [lithium deposition](https://experts.illinois.edu/en/publications/plasma-cleaning-of-lithium-off-of-collector-optics-material-for-u/) could remove the margin. Peak coating reflectance differs from complete delivery. |

## 1. Steady gain requires a separate way to remove absorbers

Use [NIST's Li²⁺ ionization energy](https://physics.nist.gov/cgi-bin/ASD/ie.pl?format=0&spectra=Li&units=1) of 122.45435913 eV. The hydrogenic 3/4 rule gives 13.4999 nm. Approximate the spontaneous 2p → 1s rate by multiplying the [hydrogen value](https://physics.nist.gov/PhysRefData/Handbook/Tables/hydrogentable3.htm) by 3⁴, the electric-dipole scaling from frequency cubed times dipole length squared. This gives A = 5.0745 × 10¹⁰ /s, a 19.71 ps lifetime. Fine structure, the metastable 2s state, polarization selection, trapping, and collisional line shifts require a more detailed model.

Let U and L count ions in 2p and 1s. With statistical sublevel mixing and the same line profiles the degeneracies are 6 and 2. Positive gain requires **U > 3L**. A single thermal population of electrons has an excitation rate per lower ion at most three times the de-excitation rate per upper ion by [detailed balance](https://link.springer.com/article/10.1007/s41116-018-0015-3). Direct excitation and spontaneous decay alone therefore cannot maintain gain. Additional reservoirs, species flow, or selective pumping change the problem.

**Test continuous stripping and recapture.** Let I₁ and I₂ denote per-ion stripping rates from 1s and 2p. Assume a stationary closed cycle with total recapture R = I₁L + I₂U. Fraction b enters 2p, the rest enters 1s. At inversion assume net additional downward flux S ≥ 0 including thermal exchange and stimulated emission. The upper-state balance is

    bR = I₂U + AU + S
    b I₁L = (1−b) I₂U + AU + S.

Even at b = 1 the lower level must clear in **less than 6.57 ps** on average, since I₁ > 3A. If I₂ ≥ 4 I₁, recycling more than 12 upper ions per lower ion also requires b > 12/13. At zero lower population the balance already fails for U > 0.

[Rate sensitivity](steady.csv) uses an illustrative [Lotz formula](https://www.osti.gov/servlets/purl/5897347), σ = 4.5 × 10⁻¹⁴ ln(E/I)/(E I) cm² with energies in eV above threshold. Maximize vσ at E/I = exp(2). Even granting every electron this optimal speed gives a peak coefficient of 1.45 × 10⁻⁹ cm³/s. At least 1.05 × 10²⁰ electrons/cm³ would be needed even at perfect return. At 2 × 10²⁰ and I₂/I₁ = 4 the required return exceeds 96.3%. The trial ratio follows by using the same coefficient at one-quarter binding energy. We also vary it independently. This envelope and the favorable recapture fraction are separate necessary tests. There is no demonstration of the required cold recapture in that hot plasma. Use [measured ground-state cross sections](https://doi.org/10.1088/0953-4075/22/3/016) and [excited-state calculations](https://www.physics.purdue.edu/~robichf/papers/jpb38_l199.pdf) for a collisional-radiative design. The formula is a proxy.

## 2. What if the electrical pulse ends before amplification?

Give every fresh ion one opportunity to emit. A stimulated transition reduces U by one and increases L by one. For net photons X extracted before transparency, U − X ≥ 3(L + X). Hence **4X ≤ U − 3L ≤ U + L**. This caps net stimulated photons at one per four participating ions for the ideal fully excited initial state. It excludes seed photons and does not cap subsequent spontaneous emission. It is conditional on rate equations, statistical mixing, no repumping or selective lower-state removal, and extraction ending at transparency. A coherently driven population transfer is outside this test.

With simultaneous preparation, upper fraction exp(−At) falls to 3/4 after 5.67 ps, equivalent to just 1.70 mm of light travel. The 5 mm transit takes 16.68 ps. The [timing sweep](timing.csv) gives a moving preparation front a chance. For an initial ground fraction q and prompt 2p branching b, average max(0, (1−q)b exp(−At) − 0.75) over local delays t from the entrance delay through an additional slip × length/c. Slip zero synchronizes preparation with the light, unity prepares the whole tube simultaneously. With perfect preparation the extracted fraction falls from 25% to 4.05% between these cases. The calculation grants instantaneous saturation, bypasses absorbing regions, and counts all remaining ions as eventual isotropic line emitters. These last assumptions strongly favor delivery.

[Inventory](inventory.csv) shows that one 0.76 J pulse contains 5.17 × 10¹⁶ photons. One emission per ion in the small capillary would require 1.46 × 10²⁰ participating ions/cm³ and at least 1.01 J to strip them from 1s before recapture, excluding preparation and losses. This is a hypothetical combination. Stimulated light alone at half transfer would require at least 2.72 × 10²⁰ prepared ions/s under the single-use limit.

## 3. Does the demonstrated gain imply useful energy?

Interpret the reported gain-length product G = 5.5 as a uniform, unsaturated line-center gain exponent across the entire bore without passive loss. For a normalized Gaussian line of frequency FWHM Δν and index near unity, use the [Einstein cross section](https://msbahae.unm.edu/Courses/464%20Laser%20Physics%20I/formula-sheet-2020.pdf).

    σ₀ = λ² A sqrt(4 ln 2 / π) / (8π Δν)
    inversion column = G / σ₀
    ideal added pulse energy ≤ bore area × (hc/λ) × G / (4 σ₀).

The [reservoir calculation](reservoir.csv) varies assumed fractional FWHM from 0.01% to 2% using Δν/ν ≈ Δλ/λ. A wider assumed line implies more inferred ions at fixed peak gain. It does not create ions. At the widest trial width the resulting limit is **1.837 mJ per refill**, or 3.67 W delivered at 4 kHz and half transfer even crediting every photon. At 0.1% the corresponding result is 0.184 W. A Gaussian output with 2% FWHM would put only 76.1% inside 13.365–13.635 nm. The amplified output could have a different profile. These are model estimates, not measured output or universal upper bounds. Gain narrowing, loss hidden in net gain, recombination during extraction, transverse gradients, or a different bore require fresh data.

## 4. Compare collection and stimulation on equal terms

Grant 4,000 sustained pulses/s at the large discharge's 25 J and 0.76 J line yield, all within the specified band. That is **100 kW stored electrical power** before charger losses and 3,040 W emitted. This 20-fold rate extrapolation from a short burst is the biggest unsupported step. No electrical, thermal, or size limit is inferred from it. Of this, 96.96 kW is outside the line and would need accounting for radiation, heat, or recovery. Compactness includes the electrodes, lithium handling, vacuum, collector, pulsed power, and cooling. A millimeter emitter cannot establish it.

Take f = clear solid angle / 4π. Treat fraction d as redirected into accepted rays with the rest isotropic. Transfer T includes all losses after geometric acceptance. With duty factor D the delivered power is 3,040 D T [d + (1−d) f]. The gain mechanism receives no additional pump energy charge in this comparison. The fixed line yield and one photon per participating ion link d to the extraction bound. If recycling changes the total yield, remeasure both terms.

| Stress test at full duty and T = 50% | Delivered | Interpretation |
|---|---:|---|
| 0.38 sr, spontaneous only | 46.0 W | Reproduces 4.60 W geometrically collected at 200 Hz before transfer. |
| 0.38 sr, all ions available for prompt extraction | 414.5 W | Even 25% directed falls short of the required 30.80%. |
| 1.5 sr, same ideal 25% directed | 516.1 W | Paper pass assumes the whole discharge can be inverted. |
| 0.38 sr, one modeled small amplifier | 49.5 W | Compare 1.84 mJ available with 234 mJ required per pulse. |
| 5 sr, spontaneous only | 604.8 W | Requires an unobstructed collector and the full high-rate pulse yield. |

[Collection budgets](results.csv) · [One-bore comparison](comparison.csv) · [Duty and loss sweep](collector.csv)

The one-bore benefit is worth just **0.0295 sr** of extra isotropic collection at 0.38 sr. This is an engineering comparison at equal throughput and fixed pulse yield. It favors measuring the angular distribution and improving access to the source before investing in gain.

With no gain, a perfect 5 sr opening at 4 kHz requires **41.34%** transfer after angular capture. At 50% transfer, losing 10% each to obstruction and downtime cuts 605 W to 490 W. Losing another 10% in line yield cuts it to 441 W. With 30% transfer even the unobstructed full-duty case gives only 363 W. Each loss is counted once. A 5 sr cone subtends about 78.22° half-angle, challenging for electrodes and debris protection. No evidence here shows a compatible scanner pupil, brightness, or collector lifetime.

## Investment decision and falsifiable next test

Measure time-resolved absolute spectral energy versus angle, position jitter, and accepted power behind a representative pupil on the **same** discharge. At 4 kHz full duty the target is 125 mJ per pulse at the interface, or 250 mJ collected at 50% onward transfer. Require sustained duty, measured spectral width and in-band energy, collector reflectance over time, and the footprint of cooling and pulsed power. If a seeded gain test is attempted, compare with seed-only and discharge-only controls, subtract transmitted seed, and integrate the accepted energy at fixed electrical input. An increase in on-axis intensity alone is insufficient.

[Lean](Check.lean) proves conditional steady-state inequalities, the single-use extraction bound, and collection comparisons using rational assumptions. [Python](model.py) supplies the atomic approximations, numerical sweeps, and experimental inputs. [Cross-checks](validate.py) independently sample the collision kernel, axial timing, and line profile and check energy accounting. See [common reproduction instructions](../00-common/README.md). For this directory alone run `python3 -B model.py`, `python3 -B validate.py`, and `lean -DwarningAsError=true Check.lean`.
