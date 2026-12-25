# Engineering guide · From a current pulse to the scanner

[Overview](README.md) · [Data audit](EVIDENCE.md) · [Calculator](explore.html) · [Experimental protocol](EXPERIMENT.md)

The engineering question is how much energy a **reproducible** lithium pinch can put through a specified optical interface for each joule drawn from the supply. This guide separates the historical apparatus, proposed hardware, and numerical assumptions. It describes a feasibility study. There is no qualified hardware design or sustained high-rate lithium dataset here.

[One discharge](#one-discharge) · [Energy walkthrough](#follow-one-pulse) · [Optics](#optical-budget) · [Electrical demand](#electrical-recovery-and-heat) · [Tradeoffs](#choosing-an-operating-point) · [Hardware](#what-must-fit-and-survive) · [Reproduction](#replay)

## One discharge

**What the team built.** The [original description, Part I, figures 1–3 and 7–8](https://www.photonicsonline.com/doc/euv-135nm-light-generation-using-a-dense-plas-0001) shows a dense plasma focus (DPF). Two electrodes share an axis. A small amount of lithium on the tip of the inner electrode changed the spectrum of a discharge in argon. The report describes a solid-state drive with magnetic pulse compression. A continuous lithium feed at 5–6 kHz is an open engineering problem.

| Phase | Physical mechanism | Observable that would explain lost output |
|---|---|---|
| Formation | A discharge through the gas makes a conducting sheet of plasma between the electrodes. A magnetic switch delays the main current while this sheet forms. | Variation in the delay between the trigger and current rise, or a lopsided image |
| Acceleration | The current density **J** interacts with its magnetic field **B**. The force per volume **J × B** drives the sheet toward the tip. | Change in the time between current rise and the EUV flash as gas conditions drift |
| Pinch | At the tip, magnetic forces compress the plasma toward the axis. A fraction of the circuit’s magnetic energy heats the small emitting region. | A broad, moving, or split source, or peak current arriving at the wrong time |
| Emission | Collisions create and excite one-electron lithium ions. Some emitted photons escape the surrounding plasma and enter the collector. | Changes in the line profile, angular output, or line energy relative to the electrical waveform |
| Reset | The plasma expands. The next shot needs reproducible gas density, lithium supply, electrode condition, and stored energy. | Falling yield within a train, missed pulses, deposition, or a drifting baseline temperature |

The rows describe a diagnostic sequence. The processes can overlap. At 200 Hz the gap between triggers is 5 ms. At 6 kHz the entire cycle has **167 µs**. An early bright pulse and a fast charger establish only parts of that cycle.

### Why this particular wavelength?

Lithium has nuclear charge +3. In Li²⁺, also called Li III, only one bound electron remains. The hydrogen-like energy levels are approximately −13.6 Z²/n² eV. For the allowed 2p → 1s transition,

    photon energy ≈ 13.6 × 3² × (1 − 1/4) = 91.8 eV
    wavelength    ≈ 1239.84 eV nm / 91.8 eV = 13.51 nm

This simple estimate explains the choice of element. The [lithium resonance transition](https://euvlsymposium.lbl.gov/pdf/2012/poster/P-SO-09.pdf#page=6) and the [measured profile in Part I](https://www.photonicsonline.com/doc/euv-135nm-light-generation-using-a-dense-plas-0001) give the experimental basis. The team reported a width of about 0.03 nm, possibly limited by the instrument. At 13.5 nm each photon carries about 1.47 × 10⁻¹⁷ J. The scanner needs about **3.40 × 10¹⁹ accepted photons per second**.

**Why more current can disappoint.** Electrons energetic enough to excite this line can also remove lithium’s last electron. A bare nucleus has no bound electron to make the transition until it captures one. A cooler outer layer can absorb the emerging photons and redirect, delay, or destroy them. The [2024 lithium review, slide 17](https://euvlitho.com/2024/S5.pdf#page=17) highlights both limitations. Increasing the lithium inventory or peak temperature can therefore reduce useful output.

A simplified accounting expression for the escaping line is

    E_line = (hc/λ) ∫∫ A₂₁ n₂ₚ(r,t) β(r,t) dV dt

Here A₂₁ is the spontaneous decay rate, n₂ₚ is the excited-ion population density, and β is the fraction of those emissions escaping directly in band, averaged over direction. Re-excitation and re-emission must be included consistently in n₂ₚ. A predictive model would need time-dependent charge states, electron excitation and recombination, plasma motion, and radiation transport. [Published lithium modeling](https://doi.org/10.1063/1.2227560) motivates those inputs. The calculations here start from the historical inferred escaping yield. They do not solve for it.

## Follow one pulse

Read down this table for the **5 kHz, 90% uptime, 90% retained yield** case. Multiply each energy by 4,500 actual pulses per elapsed second for the last column. The optical factors describe energy ratios going from one row to the next.

| Location | Basis | mJ per pulse | W over elapsed time |
|---|---|---:|---:|
| Electrical store before discharge | Historical 25 J repeated at the proposed rate | 25,000 | 112,500 |
| In-band light leaving plasma into all directions | Historical inference × 0.90 | 684.00 | 3,078.00 |
| Pointing through clear collector angles | × (5 × 0.90) / 4π | 244.94 | 1,102.23 |
| Incident on mirror after gas | × 0.91 | 222.89 | 1,003.03 |
| Reflected by collector | × 0.62 | 138.19 | 621.88 |
| After remaining optical path | × 0.90 | 124.38 | 559.69 |
| Accepted at intermediate focus | × 0.90 | **111.94** | **503.72** |

The 0.76 J reference divided by 25 J is **3.04%** conversion to in-band radiation into all directions. At the modeled 90% retention, conversion is **2.736%**. About **16.37%** of that emitted light reaches the accepted focus. Including charging loss and reported return gives **0.427%** from the charger input to the interface. The full system efficiency would be lower once auxiliaries draw power.

### Which numbers have to be measured again?

- **0.76 J** comes from a [filtered diode and spectral partition](EVIDENCE.md). A shift in the assumed share of diode signal from 69% to 68% would move the modeled 5 kHz result below target. The high-rate yield multiplier is a separate sensitivity input.
- **5 sr** describes the apparent size of the collector seen from the plasma. A steradian (sr) is a unit of solid angle. A full sphere spans 4π sr. A clear 4.5 sr is 35.81% of the sphere. The [660 mm collector study](https://www.euvlitho.com/2010/P23.pdf) supplies a size reference for a different plasma source. This discharge still needs space for electrodes, supports, shielding, diagnostics, and debris control.
- **0.91** represents the reported transmission for a specific argon column. **0.62** is a trial average mirror reflectance based on the [collector study](https://www.euvlitho.com/2010/P23.pdf). Both depend on the actual ray paths. The two final **0.90** factors allow for other optics and the fraction admitted by the scanner. A further reflection at 62% in place of the assumed 90% other optics would take 604 W at 6 kHz down to about **416 W**.
- **0.90 uptime** counts time when the source is available. Count a failed firing as a zero-energy trigger if triggers define the rate. If measuring actual successful shots per elapsed second, use that rate directly. Applying downtime again would double count the loss.

### A calculation that dispenses with isotropy

For each pulse, divide the source image, emission directions, and wavelengths into disjoint bins. Measure the in-band energy in each bin at a defined plane and the transfer to the accepted focus for the same bin.

    P_IF = Σ_pulses Σ_bins (E_bin × T_bin) / elapsed seconds

Each transfer includes only losses downstream of the measurement plane. A blocked ray has zero transfer. Weight transmission by the light incident on each part of the mirror. A bright sector behind a support contributes nothing, even if the mirror elsewhere is excellent. An independent calibrated detector at the focus should agree with the weighted sum within uncertainty.

Under the uniform transfer assumption of 0.457002 after angular selection, divide 500 W by the actual shot rate and that transfer. This gives the **required energy leaving the plasma into open directions**.

| Active rate | Needed in open angles | Mean over 4.5 sr | Needed after acceptance |
|---|---:|---:|---:|
| 5 kHz | 243.13 mJ | 54.03 mJ/sr | 111.11 mJ |
| 6 kHz | 202.61 mJ | 45.02 mJ/sr | 92.59 mJ |

These are rounded display values. Use [full precision](thresholds.csv) for decisions. In particular, 45.02 is slightly **below** the exact 6 kHz cutoff. A detector outside the gas column already sees any absorption along its path. Either reconstruct emitted energy or move the comparison plane and drop the corresponding factor.

## Optical budget

Require **500 W average at the intermediate focus** inside 13.365–13.635 nm, with full width at half maximum (FWHM) ≤ 0.270 nm. Start with [the discharge team's estimate](https://www.photonicsonline.com/doc/euv-135nm-light-generation-using-a-dense-plas-0003) of 0.76 J per pulse into 4π. This is an inferred total, already in band. Use a spontaneous emitter with no laser gain. For a uniform angular distribution,

    delivered W = active Hz × duty × in-band J per shot
                × nominal sr / (4π) × clear fraction
                × gas transmission × mirror reflectance × other optics × pupil acceptance

| Scenario | Active rate | Average delivered | What it tests |
|---|---:|---:|---|
| Historical geometry | 200 Hz | 4.60 W collected before losses | 0.38 sr during burst, no measured interface power |
| Wide collector, idealized | 4 kHz | 605 W | 5 sr, 50% total onward transfer, full yield and uptime |
| 90% uptime and 90% clear area | 4 kHz | 490 W | Same 50% transfer |
| Also retain 90% of line energy | 4 kHz | 441 W | Same 50% transfer |
| Explicit losses, before filter and pupil | 4 kHz | 498 W | Replace 50% with 91% gas and 62% mirror |
| Explicit losses, complete path | 4 kHz | **403 W** | Also 90% other optics and 90% pupil transmission |
| Same complete path | 5 kHz | **504 W** | 111.94 mJ delivered per live pulse, 111.11 mJ required |
| Same complete path | 6 kHz | 604 W | Requires 150 kW circulating stored power while running |

[Full scenarios and inverse requirements](results.csv). The 90% factors are sensitivity inputs. All percentages in a row apply together. The explicit product replaces the single 50% assumption. An inverse result above 100% or outside the accessible solid angle identifies a failed assumption. No extrapolated rate represents measured lithium performance.

## Three ways the apparent pass can fail

1. **Angular distribution.** A 5 sr cone reaches 78.22° from the axis. With the complete 4 kHz loss assumptions, reaching 500 W by increasing angle alone needs 6.204 sr, nearly the entire forward hemisphere. A central 15° hole in the 5 sr cone cuts the 403 W case to 386 W. The [angle sweep](geometry.csv) integrates a normalized angular pattern proportional to 1 + a(3 cos²θ − 1)/2. At fixed total energy and no central hole, varying a from −0.5 to +0.5 gives 378–428 W. If the assumed isotropic total came from one direction, holding that reading fixed instead gives different answers. The two reference directions are sensitivity tests. No measurement direction is inferred.
2. **Brightness.** A larger mirror cannot recover rays the scanner rejects. The [radiance test](radiance.csv) replaces the pupil factor with an admitted étendue, the product of projected source area and accepted solid angle. At a trial 3.3 mm² sr and 4 kHz with the explicit losses, the required in-band radiance integrated over one pulse is 82.9 kJ/(m² sr). For a 100 ns rectangular pulse and 0.03 nm equivalent spectral width the Planck brightness temperature is about 39 eV. A 30 eV thermal source filling that acceptance gives 236 W. This is a consistency test at assumed duration and equivalent width. It does not cap non-equilibrium emission. The equivalent disk diameter assumes angle-independent projected area. Real pupil imaging needs measured source position and size versus angle.
3. **Spectrum.** The [Gaussian sensitivity test](spectrum.csv) separately treats 0.76 J as total line energy. Centering a 0.270 nm FWHM Gaussian at 13.5 nm puts only 76.1% in the window. This reduces the idealized 605 W to about 460 W. No second spectral penalty is applied to the in-band historical estimate.

## Electrical recovery and heat

The [original waveform analysis](https://www.photonicsonline.com/doc/euv-135nm-light-generation-using-a-dense-plas-0003) estimated **19 J remaining at focus formation** and **0.081 J recovered** from 25 J initially stored. Much of the residual energy flowed into the discharge. Its availability for reuse without harming the pulse is unknown.

    charger W = actual shots/s × (25 J − reusable J per shot) / charger efficiency

At 5 kHz and 90% duty the store cycles 112.5 kW. At 95% charger efficiency and reported recovery, input is 118.0 kW. About 117.5 kW is outside delivered EUV, split between charger loss, rejected line radiation, and other energy flows. These are separate terms in the [energy ledger](recovery.csv). They do not identify where heat lands. Vacuum pumps, cooling equipment, and auxiliaries are additional loads. Hypothetical recovery cases assume unchanged yield and count total returned energy once.

**Coupled limit.** For an illustrative 100 kW charger input and 95% efficiency, the reported recovery can support only **427 W or less** with the explicit losses. To reach 500 W at the exact optical threshold would require 3.732 J reusable per shot. At a fixed 5 kHz the requirement is 3.889 J, about 48 times the reported recovery. At 80% line retention, the exact threshold moves to 5.58 kHz and 6.095 J returned. [Joint rate and recovery requirements](limits.csv). Recovery helps the electrical budget. It cannot brighten an unchanged pulse.

A 660 mm mirror and a small discharge do not define the complete footprint. No maximum envelope was specified. Require a scaled layout including access for collector replacement, pulsed power, heat exchangers, gas handling, vacuum, and shielding before classifying this as compact.

## Choosing an operating point

Use 5 kHz to test whether the basic model closes and 6 kHz to study whether higher rate buys useful margin. Compare both after temperatures and transmissions settle. A 20% increase in rate helps only if the product of delivered energy per trigger and uptime retains more than **5/6** of its original value.

| Scenario in the [calculator](explore.html) | Rate | Retained line yield | Mirror | Uptime | Delivered | Charger input |
|---|---:|---:|---:|---:|---:|---:|
| 5 kHz | 5 kHz | 90% | 62% | 90% | 503.72 W | 118.04 kW |
| 6 kHz | 6 kHz | 90% | 62% | 90% | 604.46 W | 141.64 kW |
| 6 kHz with losses | 6 kHz | 80% | 59% | 85% | 482.90 W | 133.78 kW |

The last row is an illustrative combination, with no measured probability assigned. The lower electrical demand compared with the middle row comes from running less of the time. The charger must still support a train or draw from a buffer. At 6 kHz, 25 J initially stored, 0.081 J reused, and 95% efficiency, the **active** charger requirement is 157.38 kW without buffering.

**How could the last row reach 500 W?** Holding the other factors fixed, uptime would need to increase from 85% to 88.011% or higher, or retained yield from 80% to 82.834% or higher. Each change just crosses the arithmetic threshold. Neither leaves a practical allowance for uncertainty. If a calibrated lower bound were 5% below the reading, the meter would need to show at least **526.32 W**. This 5% example is an assumed bound, distinct from the measured pulse variation in the [short burst](EVIDENCE.md).

**When extra speed buys nothing.** At a fixed average charger limit, the two constraints on the actual shot rate must overlap.

    required shots/s = 500 / accepted joules per shot
    maximum shots/s = charger limit in W × efficiency / (25 − reusable joules)
    feasible if required ≤ actual ≤ maximum

With 111.94 mJ delivered and 0.081 J reused, the 500 W goal needs about 4,467 shots/s and **117.17 kW** of charger input at 95% efficiency. A 100 kW charger would allow about 3,812 shots/s. Merely shortening the interval between pulses cannot close that gap. At 6 kHz and 90% uptime the same example limit requires **about 7.407 J** returned per pulse, compared with about 3.889 J at 5 kHz. These return figures are requirements, with no demonstrated recovery mechanism at unchanged yield.

### How to decide what to improve

| Observation on the same run | Plausible cause | Next comparison |
|---|---|---|
| Emitted line energy drops while current stays repeatable | Charge states, reabsorption, or lithium replenishment | Compare line shape and angular energy early and late in each train at matched electrical input |
| Open-angle energy holds while reflected light drops | Gas column or collector contamination | Compare transmission along a reference path with reflectance of exposed witness surfaces |
| Reflected energy holds while accepted energy drops | Source displacement, growth, or optical drift | Correlate source and pupil images with rejected energy pulse by pulse |
| Single trains pass while shift average fails | Heat, stops, or maintenance | Integrate the accepted energy over wall time and separate missed triggers from planned outages |
| Recovery rises but photons per input joule fall | The recovery circuit changes pinch timing or energy coupling | Compare accepted joules divided by net input joules with recovery on and off |

These tests distinguish candidate causes. Several can coexist. Compare integrated delivered joules per shift and per unit of site electricity, keeping bandwidth and acceptance fixed.

### Three hardware ideas worth comparing

**Keep lithium near the pinch.** The [PLEX star-pinch team](https://euvlsymposium.lbl.gov/pdf/2005/poster/1-SO-23%20McGeoch_PLEX%20Poster.pdf) operated a lithium discharge in a heat-pipe arrangement. The idea is to evaporate lithium in a hot region, condense escaping vapor in a cooler region, and return it for reuse. Their apparatus used a buffer gas and reported higher conversion with helium than argon. Test whether a controlled vapor supply can stabilize the angular yield as the head heats up. A change in gas or geometry requires a fresh measurement of the pinch, absorption, and unobstructed view. Their star pinch and the historical dense plasma focus are different devices.

**Move heat away from the vulnerable electrode.** [Cymer’s polarity comparison](https://www.nessengr.com/wp-content/uploads/2017/07/performance2004.pdf) found that reversing discharge polarity changed where energy landed and could reduce inner-electrode erosion. Much of this evidence concerns xenon. On lithium, compare wear per delivered megajoule and the thermal load on the rest of the chamber. A longer-lived electrode is valuable only if the image, yield, and surrounding hardware survive.

**Protect the mirror without losing the gain.** [Illinois researchers](https://experts.illinois.edu/en/publications/plasma-cleaning-of-lithium-off-of-collector-optics-material-for-u/) tested heat and helium plasma on lithium-exposed collector samples. They reported encouraging surface composition and roughness. The optical test here is sustained 13.5 nm reflectance across the working collector, including cleaning downtime. Start with coated witness samples alongside a reference sample.

A simple break-even rule helps rank protection options. If a barrier transmits 95% of the useful rays, it must improve the product of average reflectance and uptime by **more than 1/0.95 − 1 ≈ 5.26%** relative to the unprotected system, at unchanged emission. For example, improving a dirty mirror from 55% to 60% at equal uptime gives an effective 57% after the barrier, ahead of 55%. Protecting an already clean 62% mirror at the same reflectance reduces effective throughput to 58.9%. Compare both over the same maintenance interval, weighting reflectance by incoming light. These reflectances illustrate the decision rule.

## What must fit and survive

The optical model supplies useful **load estimates** before a component design exists. In the 5 kHz case the collector sees about 1,003 W of in-band light and reflects 622 W. Roughly 381 W goes elsewhere at that step. At 6 kHz those figures become 1,204 W, 746 W, and 457 W. The difference includes absorption and scattering. Out-of-band radiation, plasma particles, and heat conduction are additional loads. A heat-flux map needs the illuminated area and angular distribution.

| Subsystem | Engineering question | Evidence needed before calling it compact |
|---|---|---|
| Pulser and charger | How much energy actually comes back for the next shot? | Electrical waveforms, supply metering over complete trains, energy at both endpoints, rack volume, and active and average ratings |
| Discharge head and lithium supply | Can the source refresh every 167–200 µs without changing the image? | Shot-resolved images, electrode wear, lithium consumed and recovered per run, and service interval |
| Vacuum, gas, and debris control | Can the source maintain a repeatable gas column while keeping lithium off the mirror? | Transmission versus time and angle, witness samples, pumping load, and measured solid angle lost to barriers |
| Collector and relay | Can a large mirror fit around the electrodes and still image the source into the tool? | Mechanical clearance model, field and pupil maps, spectral reflectance versus incidence angle, and alignment drift |
| Heat rejection and services | Where does the electrical input go over a shift? | Calorimetry by subsystem, steady temperatures, facility loads, utilities, and space for replacement and shielding |

**A maintenance calculation.** At 6 kHz, 90% uptime permits **48 minutes of total downtime per eight hours**. If each interruption consumes 12 minutes, four consume that entire allowance. Over those eight hours the source sees 155.52 million shots. Even a hypothetical unrecovered loss of 1 nanogram per shot amounts to 0.156 g over that shift. This illustrates the measurement sensitivity needed for a mass balance. The fraction reaching a mirror or electrode must be measured separately.

Before a compactness decision, specify a maximum installed envelope, service clearances, electrical and cooling limits, allowed maintenance time, and the scanner’s actual acceptance and dose tolerances. Record the source head, power cabinets, vacuum equipment, and thermal plant separately, including any services outside the room. An eight-hour screen can reveal early failure. Commercial lifetime requires repeated runs through maintenance cycles.

## From a model to a decision

Follow the [experiment plan](EXPERIMENT.md) in order. Save one run identifier tying together trigger counts, time-resolved spectra, angular maps, delivered energy, net charger input, thermal data, and maintenance. For an eight-hour screen, require a calibrated lower bound of 14.4 MJ in the window at the accepted focus and verify the width and stability separately. If the upper bound falls short, reject the tested configuration. If bounds straddle the threshold, resolve the uncertainty before projecting a pass.

The [calculator](explore.html) implements the uniform-angle, fixed-pulse equations above. It treats the inputs as independently adjustable for sensitivity analysis. It has no model for how increasing rate alters emission, recovery, optics, or temperature. The [spectrum checker](measure.py) evaluates real calibrated bins independently. The [Lean file](Check.lean) verifies conditional inequalities, including the rate, angular thresholds, electrical ceiling, and effect of calibration. It gives no experimental confidence interval.

## Replay

From this directory run `python3 -B model.py`, `python3 -B published.py`, `python3 -B validate.py`, and `lean -DwarningAsError=true Check.lean`. The checks require the sibling #26 tables. [Full offline replay](../00-common/README.md) regenerates those first. Lean checks conditional arithmetic using outward bounds on angular acceptance and pulse yield. Angular integration, radiometry, spectral resolution, charger behavior, and the physical inputs require independent validation.
