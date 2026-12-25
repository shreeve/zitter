# 14 · Cherenkov radiation

[All 27 studies](../README.md) · Model · Use the absorption data when assessing multilayer escape in [#18](../18-nanophotonic-radiation/README.md).

**Stop bulk foil.** Of 92 elements, nine pass the index sign test somewhere in band. The strongest modeled escape ceiling is below 2.6 mW at 100 mA.

We used [CXRO scattering factors](https://henke.lbl.gov/optical_constants/asf.html) with the [Henke index convention](https://henke.lbl.gov/optical_constants/pert_form.html). For number-density factor D > 0, n′ = 1 − D f₁ and extinction κ = D f₂. Even with electron speed approaching c a propagating bulk cone requires f₁ < 0. Silicon fails across this interpolated band. [Earlier work near 99.7 eV](https://research.tue.nl/files/2268067/200410462.pdf#page=123) addresses a different wavelength.

**A density-independent screen.** In a homogeneous slab at normal incidence use the [Frank–Tamm approximation](https://www.physik.uni-hamburg.de/iexp/gruppe-hagner/pdf/mafelixbenckwitz.pdf#page=36) dN/dx dλ = 2πα(1−1/(βn′)²)/λ² above threshold. Use the optimistic normal escape length λ/(4πκ), integrating intensity attenuation from all depths. Because 1−1/(1+x)² ≤ 2x for x ≥ 0, the product bounds emerging energy per electron by α times the photon energy span times max(0,−f₁/f₂) maximized across the band. The density cancels. The maximum ratio occurs at a knot or endpoint of each linear interpolation with positive f₂. Barium leads at 1.9204 in this table. Even assigning it that best value throughout the band is inadequate. Lean checks the last power conversion using outward-rounded constants.

This is a deliberately simplified bulk model using the transparent-medium emission law with separate absorption. Near edges the database and this approximation may be inaccurate. Thin-film interfaces, material-specific fine structure, multiple radiators, and collective gain are outside the result. The ranking is a screening calculation, not measured elemental yields or a discovery claim.

[Input assumptions and accounting](../00-common/README.md) · [Calculation](model.py) · [Results](results.csv) · [Lean check](Check.lean)
