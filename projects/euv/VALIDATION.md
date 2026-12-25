# What the validation covers

All 26 cases passed local replay. [Runner](00-common/verify.py) · [Log](00-common/verified.txt)

| Check | Evidence | Limitation |
|---|---|---|
| All project files | The runner regenerates each numerical table from code and checks its shape, labels, and values within floating-point tolerance. It checks local Markdown links and the 26 summary IDs and their directories. | Reproducibility cannot verify that an experimental parameter applies to a different instrument. |
| Lean | Each file runs through the Lean kernel, checks reported axioms, and rejects warnings. #20 also preserves a checksum-verified copy of its original files and archive. | Numerical propagation and physical equations enter as assumptions. Only stated deductions are certified. |
| #01 | Two calculations address optical loss and the planar 1D gain scale separately. | A time-dependent 3D FEL calculation with measured input is needed. |
| #02 | Radiator power was reconstructed from published beam, magnet, and bunching parameters without fitting to the quoted kW. | The assumed beam quality has not been validated here. |
| #03 and #20 | A closed-form angular integral of the monochromatic kernel agrees with 32 shared finite-spectrum rows to within 0.1%. | Both share the same Thomson scattering approximation. |
| #09 | The spectral integral is repeated at double quadrature resolution. | Only the uniform bending and acceptance model was tested. |
| #14 | The data preparation script pins the CXRO source, checks 92 distinct elements, and bounds extrema under linear interpolation. | The normal-escape bulk approximation needs experimental optical data near absorption edges. |
| #20 | An independent quadrature checks four coherent cases. Energy consistency rejects the superficially successful output. | No self-consistent high-gain simulation was run. |
| #21 and #22 | Direct sampling of 50,000 pulse coordinates checks the inverse wavelength map. Forward multiplication checks every cascade's required efficiency. | No plasma propagation or nonlinear material response is simulated. |
| #23 | Direct enumeration checks accepted orders. Midpoint quadrature checks the analytic complex field integral. | Uniform-source propagation cannot predict absolute yield. |
| #24 | A stage-by-stage ledger checks stored power, work and lost light. Lean brackets the 1% stage count. | The required materials and simultaneous tuning remain unverified. |
| #25 | Solving the dispersion relation forward checks both edges. Finite differences check the bandwidth derivative. The product, power and hydrogen bounds have regression checks. | The sharp-front model predicts no amplitude. Dilute ground-state dispersion excludes nonlinear response. |
| #26 | [Cross-checks](26-stimulated-lithium/validate.py) independently sample the ionization kernel, axial timing, and spectral profile and verify collection budgets. Lean checks conditional inversion, extraction, and aperture bounds. | The gain and electrical pulse data come from different sources. There is no validated electrical gain or sustained 4 kHz operation at the assumed yield. |

[Independent calculations and regression tests](00-common/conversion_checks.py) run on regenerated tables. The 25 standalone project checks use private theorems. They are not additional claims of the main Zitter paper. The high-level review order and disposition are recorded in the [index](README.md).
