# 06 · Solid high harmonics

[All 27 studies](../README.md) · Experiment · Look for measured order-59 output and escape depth at 13.5 nm. Bulk absorption also limits [#14](../14-cherenkov/README.md).

**Stop demonstrated spectrum.** The cited multi-spot experiment reports 73 nm for harmonic 11. A near-800 nm driver needs harmonic 59 in our window.

[The 5 × 5 solid-array study](https://www.nature.com/articles/s41467-026-79834-6_reference.pdf#page=1) compares intensity gains at orders 7, 9, and 11. No such gain factor is transferable to order 59 without evidence. At 800 nm the 59th harmonic is 13.559 nm. Hitting 13.500 nm exactly would require 796.5 nm in a simple harmonic model. The grid tests possible odd orders. It does not predict generation.

As a second obstacle, the [CXRO index approximation](https://henke.lbl.gov/optical_constants/intro.html) gives an intensity escape length of 1/(2 rₑ λ N f₂). Use silicon with illustrative bulk density 2.329 g/cm³ and molar mass 28.0855 g/mol, normal escape, and no surface losses. This is a separate test material. Emission a micrometre deep loses most of its intensity. Even ignoring this absorption, 100 kW of drive at 50% transfer requires 1% conversion into this band. Reopen on measured, sustained 91.84 eV output per spot and a thermal scaling law.

[Input assumptions and accounting](../00-common/README.md) · [Calculation](model.py) · [Results](results.csv) · [Lean check](Check.lean)
