# zitter

Machine-checked mathematics for David Hestenes' zitter model of the electron, in Lean 4 with
Mathlib.

Lean proves mathematics, not physics. The physical postulates of the model are stated
explicitly — as definitions or labelled hypotheses — and everything else is proved from them.

Units: `c = 1`. Signature `(+,−,−,−)`.

## Build

```bash
lake exe cache get   # once, downloads compiled Mathlib
lake build
```

## Contents

| File | What it proves |
| --- | --- |
| `Zitter/STA.lean` | The spacetime algebra `Cl(1,3)` as Mathlib's `CliffordAlgebra` of the Minkowski form. `γ_μγ_ν + γ_νγ_μ = 2η_μν`; vectors and scalars embed faithfully; `I = γ₀γ₁γ₂γ₃` has `I² = −1`, anticommutes with vectors, commutes with bivectors, `Ĩ = I`. A `sta_norm` tactic that sorts products of `γ`s into normal form. |
| `Zitter/Rotor.lean` | The spin-plane bivector `B = γ₂γ₁ = iσ₃` with `B² = −1`; the rotor `R(θ) = cos(θ/2) − B sin(θ/2)` satisfies `RR̃ = R̃R = 1`, rotates `γ₁, γ₂` through `θ`, fixes `γ₀, γ₃` and `B`. |
| `Zitter/Kinematics.lean` | Zitter kinematics in the rest frame of the mean motion (below). |
| `Zitter/Dirac.lean` | The free Dirac–Hestenes equation and its plane waves; P2 and P3 derived from it (below). |
| `Zitter/Lorentz.lean` | Lorentz rotors = Mathlib's `spinGroup`. `v ↦ RvR̃` is a linear isometry `lorentz` of spacetime (preserves `Q` and `p·x`); products `ab` of vectors with `Q a Q b = 1` are rotors; the spin-plane rotation and the boost `Λ(α)` are rotors; `Λ(α)γ₀Λ̃ = cosh α γ₀ + sinh α γ₁`. |
| `Zitter/Covariance.lean` | Everything above in any inertial frame (below). |

## Postulates

* **P1** — the charge velocity is `u = e₀ + e₂`, where `e_μ = R γ_μ R̃`. *Not derived: this is
  the physical content the zitter model adds to Dirac's theory.*
* **P2** — in the rest frame of the mean motion, `R(τ) = exp(−B ωτ/2)`. *Derived from the
  Dirac–Hestenes equation for free plane waves (`restFrame_zitter`).*
* **P3** — `ω = 2m/ħ`. *Derived likewise.*

## Theorems from the postulates

* `vec_zitterVel` — the coordinate velocity of the helix is exactly `e₀ + e₂`.
* `Q_zitterVel`, `zitterVel_sq` — the charge velocity is lightlike: `u² = 0`.
* `hasDerivAt_zitterPos` — the worldline's derivative is that velocity.
* `hasDerivAt_center`, `Q_centerVel` — the helix centre moves with unit timelike velocity `γ₀`.
* `vec_radial`, `radial_time`, `Q_radial` — the radius vector is `e₁/ω`, purely spatial, of
  constant length `1/ω`.
* `zitter_radius` — with P3 the radius is `ħ/2m`.
* `angularMomentum`, `angularMomentum_relative` — the circulating mass has constant angular
  momentum `(m/ω) γ₁γ₂`, i.e. `(m/ω) iσ₃` in relative-space form.
* `zitter_spin` — with P3 that angular momentum is exactly Hestenes' spin `S = (ħ/2) iσ₃`.
* `spin_sq`, `spin_comoving` — `S² = −(ħ/2)²`, and `S` is the same in the comoving frame.

## Theorems of the Dirac–Hestenes equation

The equation is `∇ψ iσ₃ ħ = m ψ γ₀`. Partial derivatives are weak (tested against every linear
functional), since the Clifford algebra has no norm in Mathlib; `HasPartial.unique` shows they are
unique, so this is the equation itself, not a weakened form.

* `hasPartial_planeWave`, `nabla_planeWave` — for `ψ = ψ₀ exp(−iσ₃ p·x/ħ)`,
  `∂_μψ = −(p_μ/ħ) ψ iσ₃` and `∇ψ iσ₃ ħ = pψ`.
* `planeWave_solves_iff` — a plane wave solves the equation exactly when `p ψ₀ = m ψ₀ γ₀`.
* `massShell` — then `p² = m²` (if `ψ₀ ≠ 0`).
* `restFrame_zitter` — a nonzero positive-energy plane wave at rest that solves the equation has
  energy `m` and, along its worldline, equals `ψ₀ R(ωτ)` with `ω = 2m/ħ`: P2 and P3.
* `restFrame_solution`, `restFrame_frame` — `ψ₀ = 1` is such a solution, and its comoving frame
  `ψ γ_μ ψ̃` is exactly the zitter frame of `Kinematics`, with `e₀ = γ₀` the Dirac current.
* `wrongEnergy_not_solution` — the equation rejects a wave with energy `2m`, so the predicate is
  not vacuous.

## Theorems in any inertial frame

For any Lorentz rotor `S`, the moving electron has frame rotor `S R(ωτ)` and worldline `L_S z(τ)`.

* `vec_movingVel`, `Q_movingVel`, `hasDerivAt_movingPos` — its charge velocity is `e₀' + e₂'`,
  lightlike, and is the derivative of the worldline.
* `hasDerivAt_movingCenter`, `Q_movingCenterVel` — the centre moves with unit timelike velocity
  `v = S γ₀ S̃`, so `τ` is proper time.
* `movingRadial_orthogonal`, `moving_zitter_radius` — the radius vector is orthogonal to `v`, of
  length `ħ/2m`.
* `moving_spin`, `moving_spin_sq` — the angular momentum is `(ħ/2) S γ₁γ₂ S̃`, of invariant
  magnitude `ħ/2`.
* `movingWave_iff` — the plane wave `S exp(−iσ₃ p·x/ħ)` solves the Dirac–Hestenes equation exactly
  when `p = m v`.
* `movingWave_zitter`, `movingWave_frame` — along `x = τ v` that wave is `S R(2mτ/ħ)`, and its
  comoving frame is the moving zitter frame with `ω = 2m/ħ`: P2 and P3 in every frame.
* `boost_lorentz_basis0`, `boosted_electron` — for a boost of rapidity `α`: momentum
  `(m cosh α, m sinh α, 0, 0)` and rotor `Λ(α) R(2mτ/ħ)`.

## Roadmap

1. ~~Spacetime algebra foundations.~~
2. ~~Zitter kinematics in the rest frame.~~
3. ~~Lorentz covariance.~~
4. ~~Dirac → zitter for free plane waves, in every frame.~~ Still open: amplitudes with a density
   and Yvon–Takabayasi factor, `ψ₀ = (ρ e^{Iβ})^{1/2} S` — see step 5.
5. Equivalence of the matrix Dirac equation with the Dirac–Hestenes equation; the canonical form
   `ψ = (ρ e^{Iβ})^{1/2} R`.
6. Gordon decomposition, the rotor equation of motion in an electromagnetic field, `g = 2`.
