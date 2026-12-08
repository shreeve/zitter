# Theorems

Every result below is fully proved and rests only on Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`). All names live in the `Zitter` namespace.

## Spacetime algebra — `STA.lean`

| Theorem | Meaning |
| --- | --- |
| `Q_apply` | `Q(x) = x₀² − x₁² − x₂² − x₃²` |
| `γ_clifford` | `γ_μγ_ν + γ_νγ_μ = 2η_μν` |
| `γ_anticomm` | Distinct frame vectors anticommute |
| `vec_injective`, `algebraMap_injective`, `γ_ne_zero` | Vectors and scalars embed faithfully; the algebra is not trivial |
| `vec_eq` | `x = x⁰γ₀ + x¹γ₁ + x²γ₂ + x³γ₃` |
| `I_mul_I` | `I² = −1` |
| `γ_mul_I`, `vec_mul_I` | `I` anticommutes with vectors |
| `γγ_mul_I` | `I` commutes with bivectors |
| `reverse_I` | `Ĩ = I` |

## The spin-plane rotor — `Rotor.lean`

| Theorem | Meaning |
| --- | --- |
| `B_eq_Iσ3`, `B_mul_B` | `B = γ₂γ₁ = iσ₃`, and `B² = −1` |
| `rotor_mul_reverse`, `reverse_mul_rotor` | `RR̃ = R̃R = 1` |
| `rotor_γ1`, `rotor_γ2` | `R(θ)` turns `γ₁, γ₂` through `θ` |
| `rotor_γ0`, `rotor_γ3`, `rotor_B` | …and fixes `γ₀`, `γ₃` and the spin plane |

## Zitter kinematics at rest — `Kinematics.lean`

Postulates P1 and P2 are definitions here; P3 is a hypothesis where used.

| Theorem | Meaning |
| --- | --- |
| `vec_zitterVel` | The helix velocity is exactly `u = e₀ + e₂` |
| `Q_zitterVel`, `zitterVel_sq` | `u` is lightlike: `u² = 0` |
| `hasDerivAt_zitterPos` | `u` is the derivative of the worldline |
| `hasDerivAt_center`, `Q_centerVel` | The centre moves with unit timelike velocity `γ₀` |
| `vec_radial`, `radial_time`, `Q_radial` | The radius vector is `e₁/ω`, purely spatial, length `1/ω` |
| `hasDerivAt_radial`, `vec_circVel` | The circulation velocity is `e₂` |
| `zitter_radius` | With P3 the radius is `ħ/2m` |
| `angularMomentum`, `angularMomentum_relative` | Angular momentum `(m/ω)γ₁γ₂`, i.e. `(m/ω) iσ₃` in Pauli form |
| `zitter_spin` | With P3 it is exactly the spin `S = (ħ/2) iσ₃` |
| `spin_sq`, `spin_comoving` | `S² = −(ħ/2)²`; `S` is fixed by the rotor |

## The Dirac–Hestenes equation — `Dirac.lean`

| Theorem | Meaning |
| --- | --- |
| `HasPartial.unique` | Weak partial derivatives are unique |
| `hasPartial_planeWave` | `∂_μψ = −(p_μ/ħ) ψ iσ₃` for a plane wave |
| `nabla_planeWave` | `∇ψ iσ₃ ħ = pψ` |
| `planeWave_solves_iff` | A plane wave solves the equation ⇔ `pψ₀ = mψ₀γ₀` |
| `massShell` | Then `p² = m²` |
| `restFrame_zitter` | At rest: energy `m`, and `ψ = ψ₀ R(2mτ/ħ)` — P2 and P3 |
| `restFrame_solution`, `restFrame_frame` | `ψ₀ = 1` solves it, and its frame is the zitter frame |
| `wrongEnergy_not_solution` | A wave with energy `2m` fails: the equation is not vacuous |

## Lorentz rotors — `Lorentz.lean`

| Theorem | Meaning |
| --- | --- |
| `vec_mul_vec_mem_spin` | `ab` is a rotor when `Q(a)Q(b) = 1` |
| `spin_mul_reverse`, `spin_reverse_mul`, `conj_mul` | `RR̃ = R̃R = 1`; conjugation is multiplicative |
| `exists_conj_vec`, `vec_lorentz` | `RvR̃` is a vector: the map `lorentz` |
| `Q_lorentz`, `mdot_lorentz` | `lorentz` preserves `Q` and `p·x` |
| `hasDerivAt_lorentz` | `lorentz` commutes with differentiation |
| `rotor_mem_spin`, `boost_mem_spin` | The spin-plane rotation and the boost are rotors |
| `boost_γ0` | `Λ(α)γ₀Λ̃ = cosh α γ₀ + sinh α γ₁` |

## Any inertial frame — `Covariance.lean`

| Theorem | Meaning |
| --- | --- |
| `movingFrame` | The moving frame is `S e_μ S̃` |
| `vec_movingVel`, `Q_movingVel`, `hasDerivAt_movingPos` | Charge velocity `e₀′ + e₂′`, lightlike, derivative of the worldline |
| `hasDerivAt_movingCenter`, `Q_movingCenterVel` | Centre velocity `v = Sγ₀S̃`, unit timelike: `τ` is proper time |
| `movingRadial_orthogonal`, `moving_zitter_radius` | Radius orthogonal to `v`, length `ħ/2m` |
| `moving_spin`, `moving_spin_sq` | Spin `(ħ/2) Sγ₁γ₂S̃`, invariant magnitude `ħ/2` |
| `movingWave_iff` | `S exp(−iσ₃p·x/ħ)` solves the equation ⇔ `p = m v` |
| `movingWave_zitter`, `movingWave_frame` | Along `x = τv` it is `S R(2mτ/ħ)`: P2 and P3 in every frame |
| `boost_lorentz_basis0`, `boosted_electron` | A boost: momentum `(m cosh α, m sinh α, 0, 0)` |
