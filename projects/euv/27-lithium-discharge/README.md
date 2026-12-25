# 27 · High-repetition lithium discharge

## In basic terms

**The idea.** Replace the tin droplets and drive lasers in a chipmaking light source with a compact lithium flashlamp and a curved mirror.

**Why it works.** An electric pulse creates a magnetic field that squeezes and heats lithium gas. Some atoms lose two electrons. The remaining electron can release extreme ultraviolet (EUV) light as it drops to a lower energy level.

**Our lucky break.** Lithium naturally emits near **13.5 nm**, exactly where the scanner’s mirrors work. The [measured line](ENGINEERING.md#why-this-particular-wavelength) was **0.03 nm wide**, just one ninth of our 0.27 nm allowance (2%).

**How we could reach 500 W.** We need about **15%** of the [estimated 0.76 joule per flash](EVIDENCE.md) to reach the scanner. At 5,000 flashes per second and 90% uptime, the model gives

> **0.112 joule delivered per flash × 4,500 flashes per second ≈ 504 watts.**

**The catch.** Researchers ran lithium at 200 flashes per second for a quarter of a second. Can we run **25 times faster for hours** while keeping the flash bright, the electrodes cool, and the mirror clean?

[All 27 studies](../README.md) · [Engineering guide](ENGINEERING.md) · [Experimental evidence](EVIDENCE.md) · [Test plan](EXPERIMENT.md) · [Interactive calculator](explore.html)

## Follow one flash

Imagine a camera flash inside a mirrored bowl. The flash is a speck of hot, electrically charged gas called a **plasma**. The bowl catches some of the light and aims it through a small opening. The chipmaking machine, or scanner, accepts only the light of the right color arriving in the right place and direction.

![A lithium flash radiates toward a curved mirror. Some rays miss, some are blocked, and others converge at the intermediate focus. The modeled pulse falls from 684 to 245 to 112 millijoules.](one-flash.svg)

1. **Make the flash.** A capacitor stores electricity. A sudden current creates a magnetic field that squeezes the gas into a hot spot near an electrode tip. Physicists call that squeeze a *pinch*.
2. **Get the right color.** A lithium atom starts with three electrons. Strip away two and the remaining electron has a useful trick. When it drops from one particular excited state, it emits a photon near 13.5 nm. The atoms supply the color. Many ions can shine independently.
3. **Catch the flash.** The curved mirror forms a second bright spot called the *intermediate focus* (IF). Think of this as the handoff to the scanner. We count only the energy that fits the scanner’s opening and angles, in the wavelength range **13.365–13.635 nm**.
4. **Do it again in 167–200 microseconds.** The power supply must recharge, the gas must be ready for another squeeze, and the hot spot must reappear in the same place. Lithium that escapes onto the mirror can dim every subsequent flash.

The attraction is a simpler way to excite the light. The engineering risk moves to the electrodes, vapor supply, cooling, and collector. [Project 26](../26-stimulated-lithium/README.md) explains why we started here without adding a laser amplifier.

## How 500 watts could work

A **joule** measures energy in one flash. A **watt** means one joule arriving every second. At 5,000 flashes per second and 90% uptime, we average 4,500 flashes per elapsed second. Divide 500 by 4,500 and each flash must deliver **111.11 millijoules** on average.

The [original team](https://www.photonicsonline.com/doc/euv-135nm-light-generation-using-a-dense-plas-0003) estimated **760 millijoules in all directions**. Suppose the hot, fast-running source keeps 90% of that yield. Of the resulting 684 millijoules, about 245 travel toward open parts of our proposed collector. Gas, reflection losses, other optics, and the scanner’s acceptance leave **111.94 millijoules**. That gives **503.72 W**. Another 1% loss brings it down to **498.68 W**.

| Question | 5,000 flashes/s | 6,000 flashes/s |
|---|---:|---:|
| What must arrive per flash at 90% uptime? | 111.11 mJ | 92.59 mJ |
| What if the full historical yield holds? | 560 W | 672 W |
| What if 90% of that yield holds? | 504 W | 604 W |
| How much further loss can that case tolerate? | 0.74% | 17.28% |
| Average charger input at the assumed recovery | 118 kW | 142 kW |
| Flashes in eight hours | 129.6 million | 155.52 million |

These are **projections**. They assume the same flash energy, optical path, and power supply efficiency at both rates. The [engineering guide](ENGINEERING.md) shows each multiplier. The charger figures exclude cooling, vacuum, and other equipment. Compactness remains an open requirement for the whole installation.

**Try it yourself.** Download [explore.html](explore.html) and open it in a browser. It runs offline. Select **6 kHz**, then **6 kHz with losses**. Watch what happens when less lithium light escapes, the mirror reflects less, and the machine stops more often. Try increasing energy recovery alone and watch which number changes.

## What would make this worth building?

First find out how much of each flash actually travels toward the mirror. At 6 kHz and 90% uptime, the assumed optics need **202.61 mJ per flash in the open directions** before gas and reflection losses. The direct test avoids guessing how much light went out the back. Then track how that number, image position, and mirror reflectance change as the machine heats up.

If the yield survives, measure the light **after** the scanner’s acceptance over a complete run. Eight hours at 500 W requires **14.4 million joules** in the allowed band, including downtime. Check spectral width, dose stability, hardware wear, power, and installed size on that same system.

| If you want to… | Start here |
|---|---|
| Understand the physics, engineering tradeoffs, and failure modes | [Engineering guide](ENGINEERING.md) |
| Check the 0.76 J figure or inspect the original burst data | [Evidence audit](EVIDENCE.md) · [Digitized observations](evidence/markers.csv) |
| Design the first test or evaluate a measured spectrum | [Measurement protocol](EXPERIMENT.md) · [Spectrum checker](measure.py) |
| Audit the arithmetic and its assumptions | [Model](model.py) · [Thresholds](thresholds.csv) · [Lean proofs](Check.lean) · [Independent checks](validate.py) |
