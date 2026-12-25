# 01 · Free-electron laser

[All 27 studies](../README.md) · Simulation · Even the shorter gain estimates still need a complete accelerator layout. Compare the ring in [#02](../02-steady-state-microbunching/README.md).

**Exclude facility.** The [KEK layout, slide 8](https://conference-indico.kek.jp/event/251/contributions/4779/attachments/3282/4639/Presentation_MIchizono.pdf#page=8) shows a 150–200 m straight section. Treat the design as a power reference only.

A published 14.4 kW simulation needs 3.47% net acceptance for one scanner.

[Nakamura et al., Fig. 5](https://www.qst.go.jp/uploaded/attachment/9867.pdf) simulate 14.4 kW at 9.75 mA and 162.5 MHz with a 2% undulator taper. That taper is a magnet setting, unrelated to the requested spectral bandwidth. The [KEK design](https://conference-indico.kek.jp/event/196/contributions/3937/attachments/2694/3505/Nakamura_Presentation.pdf) uses an 800 MeV accelerator and 64 main cavities. [FLASH2 imaging](https://www.nature.com/articles/s41598-022-18605-x) establishes the wavelength experimentally on another machine.

At 800 MeV the simulated point corresponds to 7.8 MW circulating beam power, 0.185% conversion, and 88.6 µJ per pulse. Energy recovery addresses wall power. It does not create extra EUV. We vary Gaussian full width at half maximum, wavelength drift, optical losses, and maintained output relative to that simulated power. Five 70% reflections, 80% pupil transmission, and 50% sustained output give about 737 W for a centered 2% FWHM spectrum. Moving the center by 0.135 nm lowers that to 475 W. These are sensitivity assumptions.

A facility-scale design fails the compactness requirement. Obtain measured pulse spectra, accepted angular distributions, thermal and pointing stability at high duty, and actual recovery losses. Reject a single-scanner configuration if combined retained fraction drops below 500/14400. The cited calculation is SASE. A separate phase-lock requirement would demand seeding evidence.

[Input assumptions and accounting](../00-common/README.md) · [Calculation](model.py) · [Results](results.csv) · [Lean check](Check.lean)

## Independent scale check

[Gain scan](gain.py) · [432 planar scenarios](gain.csv)

For a planar radiator use [SLAC Eqs. 1–2](https://www.slac.stanford.edu/pubs/slacpubs/12750/slac-pub-12858.pdf#page=3) for the Pierce parameter ρ and 1D gain length. The power scale ρ times beam power and the length proxy of twenty gain lengths are heuristics. Neither calculates taper, shot noise, diffraction, slippage, or saturation. No reference power was used to set ρ. Use the quoted K as a planar equivalent for comparison. The proposed KEK machine has circular polarizing sections. Rounded numbers and polarization conventions preclude an exact reconstruction.

At 28 mm period, K = 1.656, 700 A peak, 100 µm assumed rms size, and 0.112% spread, the on-resonance comparator gives 801 MeV, ρ = 0.00172, and a 1.07 m gain length. Using the reported projected spread as a slice-spread proxy is a sensitivity assumption. The nominal saturation power scale is 13.4 kW. The line in the publication uses 88.2 m of magnets plus 19.04 m of gaps, five times our 21.3 m nominal **active-length proxy** including the extra distance for sustained extraction and taper. This scale mismatch is a warning against claiming a compact layout from 1D estimates. Also, the nominal ~34 fs slippage in twenty gain lengths is appreciable compared with the paper's 47 fs bunch.

232 of 432 sensitivity rows meet illustrative cuts of ≤30 m active proxy, ≤1.5 T, spread ≤ρ, and ≤10% required retained power. The shortest one assumes simultaneous 50 µm beam size, 1 kA peak, and 0.03% spread. These inputs are varied independently, so counting rows says nothing about yield. A 3D start-to-end calculation with a measured injector distribution must reproduce the reference before considering a shorter line.

The additional Lean check derives the required spectral fraction at a specified operating point. With 50% sustained output, 80% pupil, and five 70% reflections, less than 51.6% in band necessarily fails. This is a power condition alone.
