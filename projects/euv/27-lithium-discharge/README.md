# 27 · High-repetition lithium discharge

[All 27 studies](../README.md) · Model · Measure delivered joules per pulse, duty, and net electrical return on one device. [#26](../26-stimulated-lithium/README.md) explains why the gain tube is omitted.

**Decision — fund a measurement campaign only.** No compact source has been qualified here. Under explicit losses this design needs **more than 4,963 active pulses/s**. At 5 kHz, another 1% loss would take it below 500 W. The historical lithium benchmark was a quarter-second burst at 200 Hz. The central question is whether the **same device** can maintain the required energy in the accepted rays, keep its optics clean, and remove the waste heat.

[Experimental data audit](EVIDENCE.md) · [Test plan](EXPERIMENT.md) · [Calculations](model.py) · [Lean checks](Check.lean) · [Independent checks](validate.py) · [All projects](../README.md)

## In basic terms

Imagine a camera flash inside a mirrored bowl. Here the flash comes from a tiny electrical discharge in lithium vapor. The discharge strips two electrons from some lithium atoms. When the remaining electron drops from an excited state, it can give off exactly the color of extreme ultraviolet light a chipmaking machine uses, near 13.5 nm.

The flash shines in many directions. The bowl catches only part of it. Some light disappears at each optical surface, and the scanner accepts only rays arriving in the right place at the right angle. **Our 500 W target is what gets through that last opening**, averaged over time including stops. The allowed range of colors is just 13.365 to 13.635 nm.

Think of a joule as the light energy in one flash and a watt as one joule arriving every second. At 5,000 flashes per second with 90% uptime, we get 4,500 flashes per elapsed second. Each must deliver about **0.111 J** on average. The old 0.76 J estimate counts light in every direction. The big question is how much gets through after millions of flashes, as the electrodes heat up and lithium coats the mirror.

## How close has anyone come?

[The original burst graph](EVIDENCE.md) gives about 5.9% variation when digitized, consistent with the team's report. The graph has no absolute joule scale. I found no published, sustained 5–6 kHz lithium discharge demonstrating the claimed pulse yield and 500 W at the scanner. The 625 W figure in a separate lithium program was a burst-mode design specification.

At full 0.76 J yield with the assumed optical losses and 90% uptime, the model gives **560 W at 5 kHz or 672 W at 6 kHz**. At 90% yield those numbers become **504 W and 604 W**. A more direct test is to measure the in-band light pointing toward the collector. With our assumed transmission, each pulse must average 54.03 mJ per steradian over the open angles at 5 kHz or about 45.02 at 6 kHz. See the [unrounded thresholds](thresholds.csv).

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

## Replay

From this directory run `python3 -B model.py`, `python3 -B published.py`, `python3 -B validate.py`, and `lean -DwarningAsError=true Check.lean`. The checks require the sibling #26 tables. [Full offline replay](../00-common/README.md) regenerates those first. Lean checks conditional arithmetic using outward bounds on angular acceptance and pulse yield. Angular integration, radiometry, spectral resolution, charger behavior, and the physical inputs require independent validation.
