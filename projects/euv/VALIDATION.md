# What the validation covers

All 20 cases passed local replay. [Runner](00-common/verify.py) · [Log](00-common/verified.txt)

| Check | Evidence | Limitation |
|---|---|---|
| All project files | The runner regenerates each numerical table from code and checks its shape, labels, and values within floating-point tolerance. It checks local Markdown links and the 20 summary IDs. | Reproducibility cannot verify that an experimental parameter applies to a different instrument. |
| Lean | Each file runs through the Lean kernel, checks reported axioms, and rejects warnings. #20 also preserves a checksum-verified copy of its original files and archive. | Numerical propagation and physical equations enter as assumptions. Only stated deductions are certified. |
| #01 | Two calculations address optical loss and the planar 1D gain scale separately. | A time-dependent 3D FEL calculation with measured input is needed. |
| #02 | Radiator power was reconstructed from published beam, magnet, and bunching parameters without fitting to the quoted kW. | The assumed beam quality has not been validated here. |
| #03 and #20 | A closed-form angular integral of the monochromatic kernel agrees with 32 shared finite-spectrum rows to within 0.1%. | Both share the same Thomson scattering approximation. |
| #09 | The spectral integral is repeated at double quadrature resolution. | Only the uniform bending and acceptance model was tested. |
| #14 | The data preparation script pins the CXRO source, checks 92 distinct elements, and bounds extrema under linear interpolation. | The normal-escape bulk approximation needs experimental optical data near absorption edges. |
| #20 | An independent quadrature checks four coherent cases. Energy consistency rejects the superficially successful output. | No self-consistent high-gain simulation was run. |

The 19 new project checks use private theorems. They are not additional claims of the main Zitter paper. The high-level review order and disposition are recorded in the [index](README.md).
