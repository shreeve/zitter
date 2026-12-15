/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.DisplacementProjection

/-!
# Electric field of a wave with two fixed kinetic rates

A local law p₀ψ = cψ + dβψ assigns constant kinetic rates c+d
and c−d to the two β sectors. Apply the full Dirac operator to
both sides. After multiplication by β the electric commutator
acts through the same K matrices as the free displacement.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

private abbrev β₀ := CorrelationCircle.B
variable {c d : ℝ}

variable {x : Spacetime}

private theorem differentiate_rates {φ : Spinor} (hψ : Differentiable ℝ ψ)
    (hφ : Differentiable ℝ φ)
    (p : φ =ᶠ[𝓝 x] fun y => c • ψ y + d • β₀.mulVec (ψ y))
    (q : ℝ) (a : Pot) (j : Fin 4) :
    kineticColumn q a φ j x = c • kineticColumn q a ψ j x +
      d • β₀.mulVec (kineticColumn q a ψ j x) := by
  have l : Tendsto (fun r : ℝ => x + r • basis j) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun r : ℝ => x + r • basis j) by fun_prop).tendsto 0
  have h := first_line hψ x j
  have k := (h.const_smul c).add ((mulVec_line β₀ h).const_smul d)
  have e : firstD φ j x = c • firstD ψ j x + d • β₀.mulVec (firstD ψ j x) :=
    (first_line hφ x j).unique (k.congr_of_eventuallyEq (p.comp_tendsto l))
  simp only [kineticColumn, e, p.eq_of_nhds, Matrix.mulVec_sub, Matrix.mulVec_smul,
    smul_add, smul_sub, smul_comm Complex.I (_ : ℝ)]
  module

private theorem contract_rates (w : Fin 4 → Col) (c d : ℝ) :
    ∑ i, (currentMatrix i).mulVec (c • w i + d • β₀.mulVec (w i)) =
      c • (w 0 + ∑ j : Fin 3, (currentMatrix j.succ).mulVec (w j.succ)) +
      d • β₀.mulVec (w 0 - ∑ j : Fin 3, (currentMatrix j.succ).mulVec (w j.succ)) := by
  have swap (j : Fin 3) : currentMatrix j.succ * β₀ = -(β₀ * currentMatrix j.succ) := by
    have e : currentMatrix j.succ = A j := by rw [current_entries]; fin_cases j <;> rfl
    rw [e]
    exact standard_relations.anti _ _ (Fin.succ_ne_zero j)
  have z : currentMatrix 0 = 1 := by rw [current_entries]; rfl
  rw [Fin.sum_univ_succ, z, Matrix.one_mulVec]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_sum,
    Matrix.mulVec_mulVec, swap, Matrix.neg_mulVec, Finset.sum_add_distrib, smul_neg,
    Finset.sum_neg_distrib, ← Finset.smul_sum]
  module

private theorem contracted_field (a : Pot) (q : ℝ) (u : Col) (x : Spacetime) :
    β₀.mulVec (Complex.I • ∑ i, (q * strength a 0 i x) • (currentMatrix i).mulVec u) =
      ∑ i : Fin 3, (q * strength a i.succ 0 x) • (K i).mulVec u := by
  rw [Fin.sum_univ_succ, show strength a 0 0 x = 0 by rw [strength, sub_self],
    mul_zero, zero_smul, zero_add, Finset.smul_sum, Matrix.mulVec_sum]
  apply Finset.sum_congr rfl
  intro i _
  have e : currentMatrix i.succ = A i := by rw [current_entries]; fin_cases i <;> rfl
  rw [e, strength_swap, mul_neg, neg_smul, K, Matrix.smul_mulVec,
    Matrix.mulVec_smul, Matrix.mulVec_neg, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    neg_smul, smul_neg, smul_neg, smul_comm Complex.I (_ : ℝ)]

private theorem balance_rates (u t v f : Col)
    (h : t = c • u + d • β₀.mulVec u)
    (e : v = t - m • β₀.mulVec u)
    (p : c • (t - v) + d • β₀.mulVec (t + v) = m • β₀.mulVec t + f) :
    β₀.mulVec f = (2*d) • v := by
  have w := congrArg β₀.mulVec p
  have bb : β₀ * β₀ = 1 := standard_relations.square 0
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    bb, Matrix.one_mulVec] at w
  rw [e, h, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, bb, Matrix.one_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, bb,
    Matrix.one_mulVec] at w
  rw [e, h]
  linear_combination (norm := module) -w

/-- The local time law forces the Pauli displacement matrices to
map the spinor to a multiple of its spatial action. No Maxwell
equation, nonzero rate or division by a spinor is used. -/
theorem clock_commutator (eq : DiracMatrixA m 1 q a ψ)
    (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 2 ψ)
    (p : kineticColumn q a ψ 0 =ᶠ[𝓝 x] fun y => c • ψ y + d • β₀.mulVec (ψ y)) :
    ∑ i : Fin 3, (q * strength a i.succ 0 x) • (K i).mulVec (ψ x) =
      (2*d) • spatialAction q a ψ x := by
  have diff := hψ.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have v := differentiate_rates diff
    ((smooth_kineticColumn ha hψ q 0).differentiable one_ne_zero) p q a
  have w := dirac_transport eq ha hψ x 0
  simp only [v] at w
  rw [contract_rates (fun i => kineticColumn q a ψ i x) c d] at w
  rw [← contracted_field]
  refine balance_rates _ _ _ _ p.eq_of_nhds (spatialAction_time eq diff x) ?_
  rw [spatialAction, sub_neg_eq_add, ← sub_eq_add_neg]
  exact w

/-- A wave that lies locally in a single β eigenspace would have
zero spatial Dirac action there. The argument works even at nodes. -/
theorem pure_kinetic_time (eq : DiracMatrixA m 1 q a ψ) (diff : Differentiable ℝ ψ)
    {b : ℝ} (p : ∀ᶠ y in 𝓝 x, β₀.mulVec (ψ y) = b • ψ y) :
    kineticColumn q a ψ 0 x = m • β₀.mulVec (ψ x) := by
  have z : (fun _ : Spacetime => (0 : Col)) =ᶠ[𝓝 x] fun y =>
      (-b) • ψ y + (1 : ℝ) • β₀.mulVec (ψ y) := by
    filter_upwards [p] with y e
    rw [e, neg_smul, one_smul, neg_add_cancel]
  have w := differentiate_rates diff (differentiable_const _) z q a
  have r := contract_rates (fun i => kineticColumn q a ψ i x) (-b) 1
  simp_rw [← w] at r
  have nz (i : Fin 4) : kineticColumn q a (fun _ => 0) i x = 0 := by
    simp [kineticColumn, firstD]
  simp only [nz, Matrix.mulVec_zero, Finset.sum_const_zero] at r
  let t := kineticColumn q a ψ 0 x
  let v := spatialAction q a ψ x
  have e : (-b) • (t - v) + β₀.mulVec (t + v) = 0 := by
    unfold t v spatialAction
    rw [sub_neg_eq_add, ← sub_eq_add_neg]
    simpa only [one_smul] using r.symm
  have h : t - v = m • β₀.mulVec (ψ x) := by
    unfold v t
    rw [spatialAction_time eq diff, sub_sub_cancel]
  have y := congrArg β₀.mulVec e
  rw [h, Matrix.mulVec_add, Matrix.mulVec_zero, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, show β₀ * β₀ = 1 from standard_relations.square 0,
    Matrix.one_mulVec, Matrix.one_mulVec] at y
  have u := p.self_of_nhds
  change t = m • β₀.mulVec (ψ x)
  rw [u] at h ⊢
  linear_combination (norm := module) (1/2:ℝ) • h + (1/2:ℝ) • y

private theorem derivative_contraction (w : Fin 4 → ℝ) (v : Col) :
    β₀.mulVec (∑ i, (currentMatrix i).mulVec (w i • (Complex.I • v))) =
      w 0 • (Complex.I • β₀.mulVec v) -
        ∑ i : Fin 3, w i.succ • (K i).mulVec v := by
  rw [Fin.sum_univ_succ, current_entries 0, Matrix.cons_val_zero, Matrix.one_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_sum,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg (fun a : Col => w 0 • (Complex.I • β₀.mulVec v) + a) ?_
  apply Finset.sum_congr rfl
  intro i _
  have z : currentMatrix i.succ = A i := by rw [current_entries]; fin_cases i <;> rfl
  rw [z, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, K, Matrix.smul_mulVec, neg_smul, smul_neg, neg_neg]

set_option maxHeartbeats 600000 in
-- The identity contracts the differentiated wave in all four directions.
/-- A weighted version allows a spatially and temporally varying
common shift. Here w is the derivative of the shifted product less
the shift times the derivative of the weight. -/
theorem weighted_commutator (eq : DiracMatrixA m 1 q a ψ)
    (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 2 ψ)
    (p : kineticColumn q a ψ 0 x = c • ψ x + d • β₀.mulVec (ψ x))
    {s : ℝ} {w : Fin 4 → ℝ}
    (der : ∀ i, s • kineticColumn q a (kineticColumn q a ψ 0) i x =
      s • (c • kineticColumn q a ψ i x + d • β₀.mulVec (kineticColumn q a ψ i x)) +
        w i • (Complex.I • ψ x)) :
    s • (∑ i : Fin 3, (q * strength a i.succ 0 x) • (K i).mulVec (ψ x)) =
      s • ((2*d) • spatialAction q a ψ x) +
      (w 0 • (Complex.I • β₀.mulVec (ψ x)) -
        ∑ i : Fin 3, w i.succ • (K i).mulVec (ψ x)) := by
  let T := kineticColumn q a ψ 0 x
  let H := spatialAction q a ψ x
  let V := c • (T - H) + d • β₀.mulVec (T + H)
  have br : β₀.mulVec (V - m • β₀.mulVec T) = (2*d) • H := by
    refine balance_rates _ _ _ _ p (spatialAction_time eq (hψ.differentiable (by decide)) x) ?_
    unfold V
    module
  have r := congrArg (fun u : Col => s • u) (dirac_transport eq ha hψ x 0)
  rw [Finset.smul_sum] at r
  conv_lhs at r =>
    arg 2
    ext i
    rw [← Matrix.mulVec_smul, der, Matrix.mulVec_add]
  rw [Finset.sum_add_distrib] at r
  have e : (∑ i, (currentMatrix i).mulVec
      (s • (c • kineticColumn q a ψ i x + d • β₀.mulVec (kineticColumn q a ψ i x)))) = s • V := by
    have v := contract_rates (fun i => kineticColumn q a ψ i x) c d
    have h : (∑ i, (currentMatrix i).mulVec
        (c • kineticColumn q a ψ i x + d • β₀.mulVec (kineticColumn q a ψ i x))) = V := by
      rw [v]
      unfold V T H spatialAction
      rw [sub_neg_eq_add, ← sub_eq_add_neg]
    rw [← h, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => Matrix.mulVec_smul _ _ _
  rw [e] at r
  rw [← contracted_field, ← br, ← derivative_contraction, Matrix.mulVec_sub]
  have r' := congrArg β₀.mulVec r
  conv_lhs at r' => rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  conv_rhs at r' => rw [Matrix.mulVec_smul, Matrix.mulVec_add]
  unfold T
  linear_combination (norm := module) -r'

end Zitter.SelfField
