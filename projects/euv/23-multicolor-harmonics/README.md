# 23 · Multicolor phase-matched harmonics

[All 27 studies](../README.md) · Model · Test improvement over [#05](../05-gas-high-harmonics/README.md) behind the same pupil and at equal optical drive.

**Metrology only.** Three ideal lines fit in band near a 1,593 nm pump. Even granting 10⁻⁶ per line, 100 kW delivers just 0.15 W at half transfer.

[Jiao et al.](https://journals.aps.org/pra/abstract/10.1103/jzzc-zgdg) predict selective off-axis enhancement of harmonic 118 in neon, specifically at 13.5 nm. The prediction concerns angle-dependent emission. A gain outside the collector can be useless. An independent [helium experiment, Fig. 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC13788191/) found about 2.7 µW in the nominal 2% energy band on harmonic 37 with a 516 nm driver. The plasma shifted that line. The reported 10⁻⁶ conversion belongs to the lower-energy harmonic 33 over its full linewidth. We use it as a favorable sensitivity case for **each** line, without assuming it has been achieved in neon. Energy and wavelength windows differ slightly at the edges.

## Can several harmonics share the same passband?

An ideal commensurate two-color field at 1,593 and 796.5 nm can break half-cycle symmetry and admit even as well as odd orders. The integer centers of 117, 118 and 119 fit simultaneously from 1,590.435 to 1,595.295 nm of fundamental wavelength. This even includes an unshifted 1,595 nm driver. Three equal lines need **0.333% each** of the total pump energy for 100 kW and half transfer. Lean checks the endpoints at 1,593 nm and the power example. The model grants full angular acceptance before the stated transfer. Pulse reshaping, plasma blueshift, finite linewidth or spectral tails can lose an outer line. This calculation predicts neither emission at all three orders nor a narrow aggregate linewidth.

## Can a longer gas target make up the difference?

[Propagation table](propagation.csv) assumes a uniform source amplitude per meter, constant phase mismatch Δk and intensity attenuation μ = 2 rₑ λ N f₂ from the [CXRO table](../00-common/factors.csv). Integrate exp[−(μ/2 + iΔk)z] from the exit inward and square the modulus. Compare to the perfectly matched infinite-column value 4/μ². With perfect matching six absorption lengths already give 90.3% of that limit. At a trial neutral density of 10²⁴ m⁻³ the neon absorption length is about 2.18 mm. More gas at fixed density and drive has diminishing returns. The model omits ionization, focusing and pump depletion and gives no absolute yield.

The useful experiment would compare one versus two colors at **equal total input**, scanning relative phase while measuring the angle-resolved spectrum after a replica pupil. Optimize the sum of all accepted lines. The 3,333-fold gap even in the generous 100 kW case rules out funding a scanner prototype on selective enhancement alone.

[Input assumptions and accounting](../00-common/README.md) · [Calculation](model.py) · [Results](results.csv) · [Lean check](Check.lean)
