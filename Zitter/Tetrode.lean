/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Torque

/-!
# Energy-momentum tensors and P5

P5 says the electron's angular momentum `(ħ/2) iσ₃` is the orbital angular momentum `m r ∧ ṙ` of
the circulating charge. This file asks what independently defined energy-momentum tensors say.

**The Tetrode tensor** (`tetrode`). Hestenes' form of Dirac's canonical tensor gives, for each
direction `ν`, the vector `T_ν = T^μ_ν γ_μ = ħ⟨∂_νψ iσ₃ γ₀ ψ̃⟩₁ − eA_ν J`. It is gauge invariant
(`tetrode_gauge`). For a plane wave in a constant potential, `T_ν = m v_ν v`
(`tetrode_planeWave`): energy and momentum flow along the mean velocity `v`, with nothing along
the circulation `e₂` of P1's charge. In the rest frame the momentum density is zero
(`tetrode_rest`), so no orbital angular momentum of the Tetrode tensor gives the spin of a plane
wave: there the spin enters Dirac's angular momentum only as the separate spin term.

**The Belinfante term** (`integral_cross_curl`). The symmetric (Belinfante) tensor adds to the
momentum density the circulating flow `½∇×s`, with `s` the spin density. For a compactly
supported `C¹` field `s`, `∫ x × (∇×s) = 2 ∫ s`, so this flow carries orbital angular momentum
`∫ s`: exactly the spin (`belinfante_angular_momentum`). The `g = 2` reading of
`belinfante_moment` rests on two inputs that are not proved here. From classical electrodynamics:
the magnetic moment of a current `j` is `½∫x × j`. From Dirac theory (the Gordon decomposition,
`gordon_charge`): the magnetization current of `M = (e/m) s` is `(e/m)∇×s`. Given both, this
current is `2e/m` times the Belinfante flow and its moment is `(e/m)∫s`. So the `g = 2` conclusion
is conditional on these inputs. A point charge carries current `e/m` times its momentum and gives
`g = 1` (`no_orbit_gives_g2`, itself conditional on the classical loop moment).

**What this says about P5.** The spin is orbital angular momentum, but of the wave's circulating
momentum `½∇×s`, which vanishes wherever `s` is uniform (inside a plane wave) and lives where the
spin density changes, at the edge of a packet. It is not the momentum `m ṙ` of a point charge on a
helix of radius `ħ/2m`: the Tetrode momentum of a plane wave has no component along `ṙ − v`.

One input is taken from standard Dirac theory: that `tetrode` is the canonical tensor
`Re(Ψ̄ γ^μ iħ∂_νΨ) − eA_ν Ψ̄γ^μΨ` in Hestenes' notation. The Belinfante term `½∇×s` is derived
from it in `Belinfante.lean`.
-/

noncomputable section

namespace Zitter

open CliffordAlgebra Real

/-! ## The Tetrode tensor -/

/-- The Tetrode tensor `T_ν = ħ⟨∂_νψ iσ₃ γ₀ ψ̃⟩₁ − e A_ν J`, from the partial derivatives
`D μ = ∂_μψ`. For the odd element `X = ∂_νψ iσ₃ γ₀ ψ̃`, the vector part is `(X + X̃)/2`; `A_ν` is
the lower-index component `η_ν A^ν`. -/
def tetrode (ħ e : ℝ) (a : Spacetime) (ψx : STA) (D : Fin 4 → STA) (ν : Fin 4) : STA :=
  (ħ / 2) • (D ν * B * γ 0 * reverse ψx + reverse (D ν * B * γ 0 * reverse ψx)) -
    (e * (η ν * a ν)) • (ψx * γ 0 * reverse ψx)

theorem reverse_current (w : STA) : reverse (w * γ 0 * reverse w) = w * γ 0 * reverse w := by
  simp only [reverse.map_mul, reverse_reverse, reverse_γ, mul_assoc]

theorem conj_rotor_γ0 (θ : ℝ) (Y : STA) :
    rotor θ * (γ 0 * (reverse (rotor θ) * Y)) = γ 0 * Y := by
  rw [← mul_assoc, ← mul_assoc, rotor_γ0]

theorem rotor_B_mul (θ : ℝ) (Y : STA) : rotor θ * (B * Y) = B * (rotor θ * Y) := by
  rw [← mul_assoc, ← mul_assoc, rotor_comm_B]

theorem B_mul_B_mul (Y : STA) : B * (B * Y) = -Y := by
  rw [← mul_assoc, B_mul_B, neg_one_mul]

theorem η_mul_self (ν : Fin 4) : η ν * η ν = 1 := by
  fin_cases ν <;> simp [η]

/-- **The Tetrode tensor is gauge invariant**: under `ψ ↦ ψ R(χ)`, `A ↦ A + (ħ/2e)∇χ` (with the
derivatives of `ψ R(χ)` given by the product rule) it does not change. The statement carries the
product-rule derivatives as an explicit formula, not as `HasPartial` hypotheses on `ψ R(χ)`; the
link to the partials of that product is by shape (`Coupling.lean`). -/
theorem tetrode_gauge {ħ e : ℝ} (he : e ≠ 0) (a : Spacetime) (w : STA) (D : Fin 4 → STA)
    (θ : ℝ) (d : Fin 4 → ℝ) (ν : Fin 4) :
    tetrode ħ e (a + (ħ / (2 * e)) • grad d) (w * rotor θ)
        (fun μ => w * (-(d μ / 2) • (rotor θ * B)) + D μ * rotor θ) ν =
      tetrode ħ e a w D ν := by
  have h1 : w * (-(d ν / 2) • (rotor θ * B)) * B * γ 0 * reverse (w * rotor θ) =
      (d ν / 2) • (w * γ 0 * reverse w) := by
    rw [reverse.map_mul]
    simp only [mul_smul_comm, smul_mul_assoc, neg_mul, mul_assoc, rotor_B_mul, B_mul_B_mul,
      mul_neg, conj_rotor_γ0, neg_smul, smul_neg, neg_neg]
  have h2 : D ν * rotor θ * B * γ 0 * reverse (w * rotor θ) = D ν * B * γ 0 * reverse w := by
    rw [reverse.map_mul]
    simp only [mul_assoc, rotor_B_mul, conj_rotor_γ0]
  have h3 : w * rotor θ * γ 0 * reverse (w * rotor θ) = w * γ 0 * reverse w := by
    rw [reverse.map_mul]
    simp only [mul_assoc, conj_rotor_γ0]
  have hs : e * (η ν * (a + (ħ / (2 * e)) • grad d) ν) = e * (η ν * a ν) + ħ / 2 * d ν := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, grad]
    rw [show η ν * (a ν + ħ / (2 * e) * (η ν * d ν)) =
      η ν * a ν + ħ / (2 * e) * d ν * (η ν * η ν) by ring, η_mul_self]
    field_simp
  simp only [tetrode, add_mul, h1, h2, h3, hs, map_add, map_smul, reverse_current]
  module

/-- Along a plane wave the current `ψγ₀ψ̃` is `Sγ₀S̃ = v`. -/
theorem planeWave_current {S : STA} (hS : S ∈ spinGroup Q) (p : Spacetime) (ħ : ℝ)
    (x : Spacetime) :
    planeWave S p ħ x * γ 0 * reverse (planeWave S p ħ x) = vec (lorentz hS (basis 0)) := by
  rw [vec_lorentz, planeWave, reverse.map_mul]
  simp only [mul_assoc, conj_rotor_γ0]; rfl

/-- The Tetrode tensor of any plane wave `S R(2p·x/ħ)` in a constant potential, solution or not:
`T_ν = (p − eA₀)_ν v`. -/
theorem tetrode_planeWave_kinetic {S : STA} (hS : S ∈ spinGroup Q) {ħ : ℝ} (hħ : ħ ≠ 0)
    (e : ℝ) (p A₀ x : Spacetime) {D : Fin 4 → STA}
    (hD : ∀ μ, HasPartial (planeWave S p ħ) μ x (D μ)) (ν : Fin 4) :
    tetrode ħ e A₀ (planeWave S p ħ x) D ν =
      (η ν * (p ν - e * A₀ ν)) • vec (lorentz hS (basis 0)) := by
  have hD' : D ν = -(η ν * p ν / ħ) • (planeWave S p ħ x * B) :=
    (hD ν).unique (hasPartial_planeWave S p hħ x ν)
  have hX : D ν * B * γ 0 * reverse (planeWave S p ħ x) =
      (η ν * p ν / ħ) • vec (lorentz hS (basis 0)) := by
    rw [hD', ← planeWave_current hS p ħ x]
    simp only [smul_mul_assoc, mul_assoc, B_mul_B]
    simp only [← mul_assoc, mul_neg, mul_one, neg_mul, smul_neg, neg_smul, neg_neg]
  simp only [tetrode, hX, map_smul, reverse_ι, planeWave_current hS]
  match_scalars
  field_simp
  ring

/-- **The Tetrode tensor of a plane wave**: for `ψ = S R(2p·x/ħ)` solving the coupled equation
in a constant potential `A₀`, `T_ν = m v_ν v` with `v = Sγ₀S̃`. Energy-momentum flows along the
mean velocity. -/
theorem tetrode_planeWave {S : STA} (hS : S ∈ spinGroup Q) {m ħ e : ℝ} (hħ : ħ ≠ 0)
    {p A₀ : Spacetime} (h : DiracHestenesA m ħ e (fun _ => A₀) (planeWave S p ħ))
    (x : Spacetime) {D : Fin 4 → STA} (hD : ∀ μ, HasPartial (planeWave S p ħ) μ x (D μ))
    (ν : Fin 4) :
    tetrode ħ e A₀ (planeWave S p ħ x) D ν =
      (m * (η ν * lorentz hS (basis 0) ν)) • vec (lorentz hS (basis 0)) := by
  have hp := congrFun ((coupledWave_spin_iff hS hħ p A₀).mp h) ν
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hp
  rw [tetrode_planeWave_kinetic hS hħ e p A₀ x hD ν, hp]
  congr 1; ring

theorem lorentz_one (v : Spacetime) : lorentz (one_mem (spinGroup Q)) v = v := by
  apply vec_injective
  rw [vec_lorentz, one_mul, reverse.map_one, mul_one]

/-- **In the rest frame the momentum density is zero.** For the free rest-frame wave
`R(2m x⁰/ħ)`, `T_0 = m γ₀` and `T_k = 0` for `k = 1, 2, 3`: no momentum flows, so `x × T` has no
orbital angular momentum to give the spin. -/
theorem tetrode_rest {m ħ : ℝ} (hħ : ħ ≠ 0) (x : Spacetime) {D : Fin 4 → STA}
    (hD : ∀ μ, HasPartial (planeWave 1 (m • basis 0) ħ) μ x (D μ)) (ν : Fin 4) :
    tetrode ħ 0 0 (planeWave 1 (m • basis 0) ħ x) D ν = if ν = 0 then m • γ 0 else 0 := by
  have h : DiracHestenesA m ħ 0 (fun _ => 0) (planeWave 1 (m • basis 0) ħ) :=
    (diracHestenesA_zero m ħ 0 _).mpr (restFrame_solution hħ)
  rw [tetrode_planeWave (one_mem _) hħ h x hD ν, lorentz_one]
  fin_cases ν <;> simp [basis, η, γ]

/-- The equation matters: the rest-frame wave with the wrong energy `2m`, which does not solve
it (`wrongEnergy_not_solution`), has energy flux `T_0 = 2m γ₀`, not `m γ₀`. -/
theorem tetrode_wrongEnergy {m ħ : ℝ} (hħ : ħ ≠ 0) (x : Spacetime) {D : Fin 4 → STA}
    (hD : ∀ μ, HasPartial (planeWave 1 ((2 * m) • basis 0) ħ) μ x (D μ)) :
    tetrode ħ 0 0 (planeWave 1 ((2 * m) • basis 0) ħ x) D 0 = (2 * m) • γ 0 := by
  rw [tetrode_planeWave_kinetic (one_mem _) hħ 0 _ 0 x hD 0, lorentz_one]
  simp [basis, η, γ]

/-! ## The Belinfante term: the spin as circulating momentum -/

open MeasureTheory Matrix

/-- Space `ℝ³` with Lebesgue measure. -/
abbrev Space := Fin 3 → ℝ

/-- The partial derivative `∂_j f`. -/
def pd (f : Space → ℝ) (j : Fin 3) (x : Space) : ℝ := fderiv ℝ f x (Pi.single j 1)

/-- The curl `∇×s`. -/
def curl3 (s : Space → Space) (x : Space) : Space :=
  ![pd (fun y => s y 2) 1 x - pd (fun y => s y 1) 2 x,
    pd (fun y => s y 0) 2 x - pd (fun y => s y 2) 0 x,
    pd (fun y => s y 1) 0 x - pd (fun y => s y 0) 1 x]

theorem continuous_pd {f : Space → ℝ} (hf : ContDiff ℝ 1 f) (j : Fin 3) : Continuous (pd f j) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem hasCompactSupport_pd {f : Space → ℝ} (hc : HasCompactSupport f) (j : Fin 3) :
    HasCompactSupport (pd f j) :=
  hc.fderiv_apply ℝ (Pi.single j 1)

theorem integrable_coord_mul {f : Space → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (i : Fin 3) : Integrable (fun x : Space => x i * f x) :=
  ((continuous_apply i).mul hf).integrable_of_hasCompactSupport hc.mul_left

/-- **Integration by parts**: `∫ xᵢ ∂ⱼf = −δᵢⱼ ∫ f` for compactly supported `C¹` `f`. -/
theorem integral_coord_mul_pd {f : Space → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (i j : Fin 3) :
    ∫ x, x i * pd f j x = -(if i = j then ∫ x, f x else 0) := by
  have hd : ∀ x : Space, fderiv ℝ (fun y : Space => y i) x (Pi.single j 1) =
      if i = j then 1 else 0 := fun x => by
    rw [(hasFDerivAt_apply i x).fderiv]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun y : Space => y i) (g := f) (v := Pi.single j 1)
    (by simp only [hd]; exact (hf.continuous.integrable_of_hasCompactSupport hc).const_mul _)
    (integrable_coord_mul (continuous_pd hf j) (hasCompactSupport_pd hc j) i)
    (integrable_coord_mul hf.continuous hc i)
    (fun x _ => differentiableAt_apply i x) (fun x _ => (hf.differentiable one_ne_zero) x)
  simp only [hd] at key
  rw [show (∫ x, x i * pd f j x) = ∫ x, x i * fderiv ℝ f x (Pi.single j 1) from rfl, key]
  split_ifs <;> simp

/-- The `a`-component of `∫ x × (∇×s) = 2 ∫ s`, written for any `b, c` distinct from `a`. -/
theorem integral_cross_curl_aux {s : Space → Space} (hs : ∀ i, ContDiff ℝ 1 fun x => s x i)
    (hc : ∀ i, HasCompactSupport fun x => s x i) {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) :
    ∫ x, (((x b * pd (fun y => s y b) a x - x b * pd (fun y => s y a) b x) -
        x c * pd (fun y => s y a) c x) + x c * pd (fun y => s y c) a x) =
      2 * ∫ x, s x a := by
  have I : ∀ k l j : Fin 3, Integrable fun x : Space => x k * pd (fun y => s y l) j x :=
    fun k l j => integrable_coord_mul (continuous_pd (hs l) j) (hasCompactSupport_pd (hc l) j) k
  have J2 : Integrable fun x : Space =>
      x b * pd (fun y => s y b) a x - x b * pd (fun y => s y a) b x := (I _ _ _).sub (I _ _ _)
  have J3 : Integrable fun x : Space =>
      (x b * pd (fun y => s y b) a x - x b * pd (fun y => s y a) b x) -
        x c * pd (fun y => s y a) c x := J2.sub (I _ _ _)
  rw [integral_add J3 (I _ _ _), integral_sub J2 (I _ _ _), integral_sub (I _ _ _) (I _ _ _)]
  simp only [integral_coord_mul_pd (hs _) (hc _), Ne.symm hab, Ne.symm hac, ite_false,
    ite_true]
  ring

/-- **`∫ x × (∇×s) = 2 ∫ s`** for a compactly supported `C¹` field `s`, component by component. -/
theorem integral_cross_curl {s : Space → Space} (hs : ∀ i, ContDiff ℝ 1 fun x => s x i)
    (hc : ∀ i, HasCompactSupport fun x => s x i) (i : Fin 3) :
    ∫ x, (x ⨯₃ curl3 s x) i = 2 * ∫ x, s x i := by
  fin_cases i
  · change ∫ x, (x ⨯₃ curl3 s x) 0 = 2 * ∫ x, s x 0
    rw [← integral_cross_curl_aux hs hc (a := 0) (b := 1) (c := 2) (by decide) (by decide)]
    congr 1; funext x; simp [cross_apply, curl3]; ring
  · change ∫ x, (x ⨯₃ curl3 s x) 1 = 2 * ∫ x, s x 1
    rw [← integral_cross_curl_aux hs hc (a := 1) (b := 2) (c := 0) (by decide) (by decide)]
    congr 1; funext x; simp [cross_apply, curl3]; ring
  · change ∫ x, (x ⨯₃ curl3 s x) 2 = 2 * ∫ x, s x 2
    rw [← integral_cross_curl_aux hs hc (a := 2) (b := 0) (c := 1) (by decide) (by decide)]
    congr 1; funext x; simp [cross_apply, curl3]; ring

/-- **The Belinfante flow carries the spin.** The circulating momentum density `½∇×s` has
orbital angular momentum `∫ x × (½∇×s) = ∫ s`. -/
theorem belinfante_angular_momentum {s : Space → Space} (hs : ∀ i, ContDiff ℝ 1 fun x => s x i)
    (hc : ∀ i, HasCompactSupport fun x => s x i) (i : Fin 3) :
    ∫ x, (x ⨯₃ ((1 / 2 : ℝ) • curl3 s x)) i = ∫ x, s x i := by
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  rw [integral_const_mul, integral_cross_curl hs hc]
  ring

/-- **`g = 2` from the circulating flow, conditional on two inputs.** Taking the current to be the
Gordon magnetization current `j = (e/m)∇×s` (an input from Dirac theory, `gordon_charge`) and the
moment to be `½∫ x × j` (an input from classical electrodynamics), the moment is `(e/m) ∫ s`: `e/m`
times the angular momentum of `belinfante_angular_momentum`. The identification of `j` with the
magnetization current is not proved in Lean. -/
theorem belinfante_moment {s : Space → Space} (hs : ∀ i, ContDiff ℝ 1 fun x => s x i)
    (hc : ∀ i, HasCompactSupport fun x => s x i) (e m : ℝ) (i : Fin 3) :
    (1 / 2 : ℝ) * ∫ x, (x ⨯₃ ((e / m) • curl3 s x)) i = (e / m) * ∫ x, s x i := by
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  rw [integral_const_mul, integral_cross_curl hs hc]
  ring

/-- The integral identity is not vacuous. (Lean gives a non-integrable function the integral
`0`, so for a field like a uniform `s` both sides would be `0`; compact support rules that out.)
A smooth bump gives a compactly supported spin density with `∫ s ≠ 0`. -/
theorem belinfante_nonvacuous : ∃ s : Space → Space, (∀ i, ContDiff ℝ 1 fun x => s x i) ∧
    (∀ i, HasCompactSupport fun x => s x i) ∧ ∫ x, s x 2 ≠ 0 := by
  let f : ContDiffBump (0 : Space) := ⟨1, 2, one_pos, one_lt_two⟩
  let e : Space := Pi.single 2 1
  refine ⟨fun x => f x • e, fun i => ?_, fun i => ?_, ?_⟩
  · have hf : ContDiff ℝ 1 f := f.contDiff
    simpa only [Pi.smul_apply, smul_eq_mul] using hf.mul (contDiff_const (c := e i))
  · have : HasCompactSupport (⇑f * fun _ => e i) := f.hasCompactSupport.mul_right
    exact this
  · simpa [e] using f.integral_pos.ne'

/-- The current is `2e/m` times the momentum at every point. -/
theorem belinfante_ratio (s : Space → Space) (e m : ℝ) (x : Space) :
    (e / m) • curl3 s x = (2 * e / m) • ((1 / 2 : ℝ) • curl3 s x) := by
  rw [smul_smul]; congr 1; ring

end Zitter
