/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.CrossingMass

/-!
# A local magnetic calibration

With the same sign convention as in the magnetic energy
calculation, q B depends only on the spatial field strength.
It is parallel or antiparallel to the local unit field.
The length used to write the prescribed potential cancels
out of the transverse-speed measurement.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Spinor := Spacetime → Fin 4 → ℂ
private abbrev Pot := Spacetime → Spacetime
open scoped Matrix
variable {ψ : Spinor} {q g P R V m t : ℝ} {γ : ℝ → Spacetime}
variable {s r : ℝ} {a : Pot} {x : Spacetime}

/-- Charge times the magnetic field, using upper spatial
components of the potential for the spatial curl. -/
def chargeMagnetic (q : ℝ) (a : Spacetime → Spacetime) (x : Spacetime) : Space :=
  ![-q * strength a 2 3 x,-q * strength a 3 1 x,-q * strength a 1 2 x]

theorem chargeMagnetic_hopf (hq : q ≠ 0) (g : ℝ) (x : Spacetime) :
    chargeMagnetic q (hopfPotential q g) x =
      (4*g/lossDen x^2) • (fun i : Fin 3 => hopfUnit x i.succ) := by
  obtain ⟨u,v,w⟩ := loss_magnetic hq x
  have p := lossDen_pos x
  funext i
  fin_cases i <;> simp [chargeMagnetic,hopf_strength hq,u,v,w,hopfUnit] <;> field_simp <;> ring

theorem chargeMagnetic_examples (a : Pot) (x : Spacetime) :
    chargeMagnetic 0 a x = 0 ∧ chargeMagnetic 1 (hopfPotential 1 5) 0 = ![0,0,20] := by
  constructor
  · funext i
    fin_cases i <;> simp [chargeMagnetic]
  rw [chargeMagnetic_hopf one_ne_zero,hopfUnit_examples.1]
  funext i
  fin_cases i <;> norm_num [basis,lossDen,Pi.single_apply,Fin.ext_iff]

theorem dilate_chargeMagnetic (ha : Differentiable ℝ a) (q r : ℝ) (x : Spacetime) :
    chargeMagnetic q (dilatePotential r a) x = r^2 • chargeMagnetic q a (r • x) := by
  funext i
  fin_cases i <;> simp [chargeMagnetic,dilate_strength ha] <;> ring

theorem radius3_dot (u : Space) : radius3 u ^ 2 = u ⬝ᵥ u := by
  rw [radius3_sq]
  simp [dotProduct,sq]

theorem radius3_smul (r : ℝ) (u : Space) : radius3 (r • u) = |r| * radius3 u := by
  apply (sq_eq_sq₀ (show 0 ≤ radius3 _ from norm_nonneg _)
    (mul_nonneg (abs_nonneg _) (show 0 ≤ radius3 u from norm_nonneg _))).mp
  simp only [radius3_sq,mul_pow,sq_abs,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]

theorem chargeMagnetic_size (hq : q ≠ 0) (g : ℝ) (x : Spacetime) :
    radius3 (chargeMagnetic q (hopfPotential q g) x) = 4*|g|/lossDen x^2 := by
  have p : radius3 (fun i : Fin 3 => hopfUnit x i.succ) = 1 := by
    apply (sq_eq_sq₀ (show 0 ≤ radius3 _ from norm_nonneg _) zero_le_one).mp
    rw [one_pow,radius3_sq]
    exact hopfUnit_length x
  rw [chargeMagnetic_hopf hq,radius3_smul,p,mul_one,abs_div,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 4),abs_of_nonneg (sq_nonneg (lossDen x))]

theorem radius3_cross (u v : Space) :
    radius3 (u ⨯₃ v) ^ 2 = radius3 u ^ 2 * radius3 v ^ 2 - (u ⬝ᵥ v) ^ 2 := by
  rw [radius3_dot,cross_dot_cross,radius3_dot,radius3_dot,dotProduct_comm v u,sq]

theorem hopf_magnetic_cross (hq : q ≠ 0) (g : ℝ) (x : Spacetime) (v : Space) :
    let H := chargeMagnetic q (hopfPotential q g) x
    radius3 (H ⨯₃ v) ^ 2 = radius3 H ^ 2 *
      (radius3 v ^ 2 - (∑ i : Fin 3, hopfUnit x i.succ * v i) ^ 2) := by
  intro H
  unfold H
  rw [radius3_cross,chargeMagnetic_size hq,chargeMagnetic_hopf hq,smul_dotProduct,smul_eq_mul]
  simp only [dotProduct,div_pow,mul_pow,sq_abs]
  ring


theorem round_magnetic_product (hm : m ≠ 0)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P)
    (h : DifferentiableAt ℝ γ s)
    (spots : ∃ᶠ r in 𝓝[≠] s, γ r 0 = r ∧ NullAt ψ (γ r)) :
    let H := chargeMagnetic q (hopfPotential q g) (γ s)
    0 < radius3 H ∧ radius3 H * (pathSpeed γ s ^ 2 - alongCurrent ψ γ s ^ 2) = 5*m^2 := by
  intro H
  obtain ⟨hq,hg,_,k⟩ := round_spot_transverse hm eq hψ zero charge shell h spots
  have p := lossDen_pos (γ s)
  unfold H
  rw [chargeMagnetic_size hq,hg,k]
  constructor
  · positivity
  field_simp
  ring

theorem round_magnetic_crossing (hm : m ≠ 0)
    (eq : DiracMatrixA m 1 q (hopfPotential q g) ψ) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ x, spatialAction q (hopfPotential q g) ψ x = 0)
    (charge : chargeAt ψ t ≠ 0)
    (shell : ∀ w : Spacetime, w 0 = t → lossDen w = 2 → waveCurrent (ψ w) 0 = P)
    (h : DifferentiableAt ℝ γ s)
    (spots : ∃ᶠ r in 𝓝[≠] s, γ r 0 = r ∧ NullAt ψ (γ r)) :
    let H := chargeMagnetic q (hopfPotential q g) (γ s)
    let v : Space := fun i => deriv γ s i.succ
    0 < radius3 H ∧ radius3 (H ⨯₃ v) ^ 2 = 5*m^2 * radius3 H := by
  intro H v
  obtain ⟨hq,_,y,_⟩ := round_spot_transverse hm eq hψ zero charge shell h spots
  obtain ⟨p,k⟩ := round_magnetic_product hm eq hψ zero charge shell h spots
  rw [hopf_along_square eq hψ zero charge y] at k
  refine ⟨p,?_⟩
  rw [hopf_magnetic_cross hq]
  change radius3 H ^ 2 * (pathSpeed γ s ^ 2 - _) = _
  rw [← k]
  ring

end Zitter.SelfField
