/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BreitDirections
import Zitter.BreitMeasurement

/-!
# Convergence of the transverse difference

The estimates for real energy followed by three-momentum apply to
arbitrary constant matrices. Using a single diagonal matrix in the
y or z slot therefore tests the scalar weights m² + l_y² and m² + l_z².
These auxiliary matrices are used only to prove integrability. They
are not a physical representation of the Clifford algebra.
-/

noncomputable section
namespace Zitter.Breit
open Vertex Causal Dressed MeasureTheory Complex

variable {m b : ℝ}

private def test : Axis → Fin 4 → SpinMatrix 2
  | .y => ![0,0,!![1,0; 0,-1],0]
  | .z => ![0,0,0,!![1,0; 0,-1]]

private def coordinate : Axis → Space → ℝ
  | .y => fun q => q 1
  | .z => fun q => q 2

private lemma test_real (a : Axis) (hm : 0 < m) (hb : 0 < b) (q : Space) (x : ℝ) :
    let G := test a
    let p := breit m (-b)
    let k := breit m b
    let T := triangle G m p k (four x q)
    let S := 4*m^2 - -4*b^2
    readShell G m p k T = 4*m^4*(m^2+(coordinate a q)^2) / ((-4*b^2)*S) ∧
    readShell G m p k (I • T) = 0 := by
  dsimp only
  have st (X : SpinMatrix 2) : spinTrace X = X.trace.re := rfl
  simp only [readShell, LinearMap.coe_mk, AddHom.coe_mk, pauliRead, breit_transfer, st]
  have u : 0 < 4*m^2 - -4*b^2 := by linarith [sq_pos_of_pos hm, sq_pos_of_pos hb]
  cases a <;>
    simp [shell, triangle, photonNumerator, contract, fermion, slash, breit, four, test,
      coordinate, η, Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_four, Fin.sum_univ_two, real_smul, mul_re, mul_im]
  all_goals
    field_simp
    ring

private lemma test_num (a : Axis) (hm : 0 < m) (hb : 0 < b) (q : Space) (x : ℝ) :
    numerator (test a) m (breit m (-b)) (breit m b) q x =
      (4 * (m:ℂ)^4 / ((-4 * (b:ℂ)^2) * (4*(m:ℂ)^2 - -4*(b:ℂ)^2))) *
        ((m:ℂ)^2 + (coordinate a q:ℂ)^2) := by
  have v := (test_real a hm hb q x).2
  rw [← project_real, map_smul, smul_eq_mul, I_mul_re, neg_eq_zero] at v
  rw [numerator, ← Complex.re_add_im
    (project (test a) m (breit m (-b)) (breit m b)
      (triangle (test a) m (breit m (-b)) (breit m b) (four x q))),
    v, ofReal_zero, zero_mul, add_zero, project_real, (test_real a hm hb q x).1]
  push_cast
  ring

/-- The contribution that changes sign when the two transverse
coordinates are exchanged. -/
def difference (P : ℂ → ℂ) (m b V ε : ℝ) (q : Space) (x : ℝ) :=
  let l := four x q
  let z := invariant ε q x
  ((q 1:ℂ)^2 - (q 2:ℂ)^2) /
    (pole ε (Q (breit m (-b)-l)-m^2) * pole ε (Q (breit m b-l)-m^2)) *
    (P z - P (z - V))

private lemma difference_eq (hm : 0 < m) (hb : 0 < b) (P : ℂ → ℂ) (V ε : ℝ)
    (q : Space) (x : ℝ) :
    difference P m b V ε q x =
      ((-4*(b:ℂ)^2) * (4*(m:ℂ)^2 - -4*(b:ℂ)^2) / (4*(m:ℂ)^4)) *
        (inserted P V (test .y) m ε (breit m (-b)) (breit m b) q x -
         inserted P V (test .z) m ε (breit m (-b)) (breit m b) q x) := by
  have w : (b:ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  have v : (m:ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  have u : 4*(m:ℂ)^2 - -4*(b:ℂ)^2 ≠ 0 := by
    have h : 0 < 4*m^2 - -4*b^2 := by linarith [sq_pos_of_pos hm, sq_pos_of_pos hb]
    exact_mod_cast h.ne'
  simp only [difference, inserted, fermions, test_num _ hm hb, coordinate]
  have e (A B D f g i j : ℂ) (ha : A ≠ 0) (hb : B ≠ 0) :
      (i - j) / D * f = B / A * (A / B * (g+i) / D * f - A / B * (g+j) / D * f) := by
    have ab : B/A * (A/B) = 1 := by field_simp
    rw [← sub_mul, ← sub_div, ← mul_sub, add_sub_add_left_eq_sub, ← mul_assoc,
      ← mul_div_assoc, ← mul_assoc, ab, one_mul]
  exact e _ _ _ _ _ _ _ (by positivity) (mul_ne_zero (by positivity) u)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  {f w : X → ℝ} {d ε V : ℝ}

/-- Absolute convergence in energy at every spatial momentum, then
absolute convergence of the resulting spatial integral. No interchange
of spatial momentum with real energy is needed. -/
theorem difference_integrable (hm : 0 < m) (hb : 0 < b) (hε : 0 < ε) (hV : 0 ≤ V)
    (mf : Measurable f) (mw : Measurable w) (hd : 0 < d) (hw : ∀ᵐ i ∂μ, d ≤ w i)
    (fin : Integrable (fun i => f i / w i) μ) :
    (∀ q, Integrable (difference (resolvent μ f w) m b V ε q)) ∧
      Integrable (fun q => ∫ x, difference (resolvent μ f w) m b V ε q x) := by
  have ht : Q (breit m b - breit m (-b)) < 0 := by
    rw [breit_transfer]
    exact mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hb)
  have t := hw.mono fun _ e => hd.trans_le e
  have left (a : Axis) (q : Space) := (energy_exchange mf mw t fin (test a)
    (breit_shell m (-b)) (breit_shell m b) hε hV q).1
  have right (a : Axis) := (spatial_exchange mf mw hd hw fin (test a) hm
    (breit_shell m (-b)) (breit_shell m b) ht hε hV 1).1
  constructor
  · intro q
    rw [funext (difference_eq hm hb (resolvent μ f w) V ε q)]
    exact ((left .y q).sub' (left .z q)).const_mul _
  simp only [difference_eq hm hb, integral_const_mul, integral_sub (left .y _) (left .z _)]
  exact ((right .y).sub' (right .z)).const_mul _

variable (P : ℂ → ℂ)

private def exchange : Space ≃ᵐ Space :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => ℝ) (Equiv.swap 1 2)

private lemma exchange_odd (m b V ε : ℝ) (q : Space) (x : ℝ) :
    difference P m b V ε (exchange q) x = -difference P m b V ε q x := by
  let e := Equiv.swap (1 : Fin 3) 2
  have a (k : Fin 3) : exchange q (e k) = q k :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) e q k
  have ex : exchange q 0 = q 0 := by
    simpa only [show e 0 = 0 by decide] using a 0
  have ey : exchange q 1 = q 2 := by
    simpa only [e, Equiv.swap_apply_right] using a 2
  have ez : exchange q 2 = q 1 := by
    simpa only [e, Equiv.swap_apply_left] using a 1
  have e1 : invariant ε (exchange q) x = invariant ε q x := by
    simp only [invariant, minkowski, magnitude, ex, ey, ez]
    ring_nf
  have e2 (u : ℝ) : Q (breit m u - four x (exchange q)) = Q (breit m u - four x q) := by
    simp [Q_apply, breit, four, ex, ey, ez]
    ring
  simp only [difference, e1, e2, ey, ez]
  rw [← neg_sub, neg_div, neg_mul]

private lemma exchange_integral (m b V ε : ℝ) :
    (∫ q, ∫ x, difference P m b V ε q x) = 0 := by
  have p : MeasurePreserving exchange volume volume :=
    volume_measurePreserving_piCongrLeft _ (Equiv.swap (1:Fin 3) 2)
  have a := p.integral_comp' (fun q => ∫ x, difference P m b V ε q x)
  simp only [exchange_odd P, integral_neg] at a
  linear_combination (-1/2 : ℂ) * a

/-- The entire anisotropic remainder integrates to zero. Both
integrability assertions hold with the same finite regulators. -/
theorem difference_cancels (hm : 0 < m) (hb : 0 < b) (hε : 0 < ε) (hV : 0 ≤ V)
    (mf : Measurable f) (mw : Measurable w) (hd : 0 < d) (hw : ∀ᵐ i ∂μ, d ≤ w i)
    (fin : Integrable (fun i => f i / w i) μ) :
    (∀ q, Integrable (difference (resolvent μ f w) m b V ε q)) ∧
      Integrable (fun q => ∫ x, difference (resolvent μ f w) m b V ε q x) ∧
      (∫ q, ∫ x, difference (resolvent μ f w) m b V ε q x) = 0 := by
  obtain ⟨l,r⟩ := difference_integrable hm hb hε hV mf mw hd hw fin
  exact ⟨l,r,exchange_integral _ m b V ε⟩

end Zitter.Breit
