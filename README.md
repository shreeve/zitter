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

## Postulates (not proved)

* **P1** — the charge velocity is `u = e₀ + e₂`, where `e_μ = R γ_μ R̃`.
* **P2** — in the rest frame of the mean motion, `R(τ) = exp(−B ωτ/2)`.
* **P3** — `ω = 2m/ħ`.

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

## Roadmap

1. ~~Spacetime algebra foundations.~~
2. ~~Zitter kinematics in the rest frame.~~
3. Lorentz covariance: carry the results to a boosted frame `R = Λ R(τ)`; prove that a general
   rotor maps vectors to vectors and preserves `Q`.
4. Dirac → zitter: free positive-energy plane-wave solutions of the Dirac–Hestenes equation
   `∇ψ Iσ₃ ħ = m ψ γ₀` have the form of P2 with P3's frequency, turning P2 and P3 into theorems.
5. Equivalence of the matrix Dirac equation with the Dirac–Hestenes equation; the canonical form
   `ψ = (ρ e^{Iβ})^{1/2} R`.
6. Gordon decomposition, the rotor equation of motion in an electromagnetic field, `g = 2`.
