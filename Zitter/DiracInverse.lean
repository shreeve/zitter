/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.MassFrame

/-!
# The inverse equation for one fixed Dirac spinor

Which real potentials and masses admit the very same complex
wave? Only the four coordinate derivatives in DiracMatrixA are
used. Zero charge, zero mass, null currents and nodes are included.
Effective potentials are contravariant and include the charge.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
private abbrev β₀ := CorrelationCircle.B
variable {ψ φ : Spinor} {a b : Pot} {q p m n : ℝ} {x : Spacetime}

/-- The mass and potential terms in Hamiltonian form. The time
component acts on u itself. The remaining coefficients in the
orthogonal frame are m, −w¹, −w², −w³. -/
def columnSource (m : ℝ) (w : Spacetime) (u : Col) : Col :=
  w 0 • u + massFrame (Fin.cons (α := fun _ => ℝ) m (fun i => -w i.succ)) u

theorem columnSource_expand (m : ℝ) (w : Spacetime) (u : Col) :
    columnSource m w u = m • β₀.mulVec u +
      ∑ i, (η i * w i) • (currentMatrix i).mulVec u := by
  rw [columnSource, massFrame, Fin.sum_univ_succ, Fin.sum_univ_succ (f :=
    fun i => (η i * w i) • (currentMatrix i).mulVec u)]
  have signs (i : Fin 3) : η i.succ = -1 := by fin_cases i <;> rfl
  simp only [Fin.cons_zero, Fin.cons_succ, show η 0 = 1 by rfl, signs, neg_one_mul, one_mul,
    current_succ_matrix, current_entries 0, Matrix.cons_val_zero, Matrix.one_mulVec]
  exact add_left_comm _ _ _

theorem columnSource_sub (m n : ℝ) (w z : Spacetime) (u : Col) :
    columnSource m w u - columnSource n z u = columnSource (m-n) (w-z) u := by
  simp only [columnSource_expand, Pi.sub_apply, mul_sub, sub_smul, Finset.sum_sub_distrib]
  abel

private theorem beta_injective : Function.Injective (Matrix.mulVec β₀) := by
  intro u v h
  have k := congrArg (Matrix.mulVec β₀) h
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, show β₀ * β₀ = 1 from
    standard_relations.square 0, Matrix.one_mulVec, Matrix.one_mulVec] at k

/-- The Hamiltonian form with the exact derivative hypotheses of
the original matrix equation. No differentiability of the potential
or continuity of the partial derivatives is needed. -/
theorem dirac_column_iff :
    DiracMatrixA m 1 q a ψ ↔ ∀ y, ∃ D : Fin 4 → Col,
      (∀ i, HasDerivAt (fun t : ℝ => ψ (y + t • basis i)) (D i) 0) ∧
      ∑ i, (currentMatrix i).mulVec (Complex.I • D i) = columnSource m (q • a y) (ψ y) := by
  unfold DiracMatrixA
  refine forall_congr' fun y => exists_congr fun D => and_congr_right fun _ => ?_
  rw [one_smul, ← beta_injective.eq_iff, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.mulVec_smul, Matrix.mulVec_sum, Matrix.mulVec_sum, sub_eq_iff_eq_add,
    columnSource_expand]
  have e (i) : η i • (currentMatrix i).mulVec (ψ y) =
      β₀.mulVec ((γhat i).mulVec (ψ y)) := by
    rw [currentMatrix, ← Matrix.mulVec_mulVec, γhatUp, Matrix.smul_mulVec, Matrix.mulVec_smul,
      smul_smul, η_mul_self, one_smul]
  have f (i) : (η i * (q • a y) i) • (currentMatrix i).mulVec (ψ y) =
      q • β₀.mulVec (a y i • (γhat i).mulVec (ψ y)) := by
    rw [Pi.smul_apply, smul_eq_mul, mul_comm (η i), mul_smul, e, mul_smul, Matrix.mulVec_smul]
  simp only [f]
  simp only [Finset.smul_sum, Matrix.mulVec_smul, currentMatrix, ← Matrix.mulVec_mulVec]

theorem columnSource_kernel (m : ℝ) (w : Spacetime) (u : Col) :
    columnSource m w u = 0 ↔
      w 0 * (Q (waveCurrent u) - scalarDensity u ^ 2) = 0 ∧
      w 0 * scalarDensity u + m * waveCurrent u 0 = 0 ∧
      ∀ i, w i * waveCurrent u 0 = w 0 * waveCurrent u i := by
  rw [columnSource, massFrame_kernel, Fin.forall_fin_succ, Fin.forall_fin_succ (P :=
    fun i => w i * waveCurrent u 0 = w 0 * waveCurrent u i)]
  simp only [Fin.cons_zero, massMoments_zero, Fin.cons_succ, massMoments_succ, neg_mul,
    ← sub_eq_add_neg, sub_eq_zero, true_and]
  exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun _ => eq_comm

/-- Necessary and sufficient conditions for the same spinor to
solve both Dirac equations. They hold without divisions at nodes. -/
theorem same_spinor_iff (eq : DiracMatrixA m 1 q a ψ) :
    DiracMatrixA n 1 p b ψ ↔ ∀ y,
      let w := q • a y - p • b y
      let J := waveCurrent (ψ y)
      let σ := scalarDensity (ψ y)
      w 0 * (Q J - σ ^ 2) = 0 ∧ w 0 * σ + (m-n) * J 0 = 0 ∧
      ∀ i, w i * J 0 = w 0 * J i := by
  rw [dirac_column_iff] at eq ⊢
  refine forall_congr' fun y => ?_
  obtain ⟨D, hD, e⟩ := eq y
  dsimp only
  rw [← columnSource_kernel, ← columnSource_sub, sub_eq_zero, ← e]
  constructor
  · rintro ⟨E, hE, r⟩
    rwa [show D = E from funext fun i => (hD i).unique (hE i)]
  · exact fun h => ⟨D, hD, h⟩

/-- The potential difference of two realizations of the same
spinor has invariant square (m−n)² wherever the wave is present.
This includes the null freedom when the two masses coincide. -/
theorem mass_difference_shell (e : DiracMatrixA m 1 q a ψ) (f : DiracMatrixA n 1 p b ψ)
    (pos : 0 < waveCurrent (ψ x) 0) :
    Q (q • a x - p • b x) = (m - n) ^ 2 := by
  let w := q • a x - p • b x
  let J := waveCurrent (ψ x)
  let σ := scalarDensity (ψ x)
  obtain ⟨h, k, g⟩ : w 0 * (Q J - σ ^ 2) = 0 ∧ w 0 * σ + (m-n) * J 0 = 0 ∧
      ∀ i, w i * J 0 = w 0 * J i := (same_spinor_iff e).mp f x
  have z : J 0 ≠ 0 := pos.ne'
  apply mul_right_cancel₀ (pow_ne_zero 2 z)
  calc
    Q w * J 0 ^ 2 = (w 0) ^ 2 * Q J := by
      rw [Q_apply, Q_apply, sub_mul, sub_mul, sub_mul, ← mul_pow, ← mul_pow, ← mul_pow,
        ← mul_pow, g 1, g 2, g 3]
      ring
    _ = (w 0 * σ) ^ 2 := by linear_combination w 0 * h
    _ = (m - n) ^ 2 * J 0 ^ 2 := by rw [eq_neg_of_add_eq_zero_left k, neg_sq, mul_pow]

/-- Pointwise bound. Agreement in scalar potential at one nonzero
event fixes the mass even if the vector potentials differ. -/
theorem mass_difference_bound (e : DiracMatrixA m 1 q a ψ) (f : DiracMatrixA n 1 p b ψ)
    (pos : 0 < waveCurrent (ψ x) 0) :
    |m - n| ≤ |q * a x 0 - p * b x 0| := by
  have h := mass_difference_shell e f pos
  rw [Q_apply] at h
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs, sq_abs, ← h]
  change _ ≤ (q * a x 0 - p * b x 0) ^ 2
  exact ((sub_le_self _ (sq_nonneg _)).trans (sub_le_self _ (sq_nonneg _))).trans
    (sub_le_self _ (sq_nonneg _))

theorem same_scalar_potential_mass (e : DiracMatrixA m 1 q a ψ) (f : DiracMatrixA n 1 p b ψ)
    (pos : 0 < waveCurrent (ψ x) 0) (h : q * a x 0 = p * b x 0) : m = n := by
  simpa [h, sub_eq_zero] using mass_difference_bound e f pos

/-- Both potentials may tend to the same value along an arbitrarily
thin sequence, provided the spinor is nonzero along it. -/
theorem asymptotic_mass_unique (e : DiracMatrixA m 1 q a ψ) (f : DiracMatrixA n 1 p b ψ)
    {z : ℕ → Spacetime} (pos : ∀ i, 0 < waveCurrent (ψ (z i)) 0)
    (h : Tendsto (fun i => q * a (z i) 0 - p * b (z i) 0) atTop (𝓝 0)) : m = n := by
  have g := ge_of_tendsto h.abs (Eventually.of_forall fun i => mass_difference_bound e f (pos i))
  simpa [sub_eq_zero] using g

/-- At fixed nonzero target coupling, a real potential for every
target mass whenever the scalar density is nonzero and the
pseudoscalar vanishes off the nodes. Division by zero at a node
sets the correction there to zero. No regularity at nodes is claimed. -/
theorem mass_reassignment (e : DiracMatrixA m 1 q a ψ) (hp : p ≠ 0)
    (h : ∀ y, waveCurrent (ψ y) 0 ≠ 0 → scalarDensity (ψ y) ≠ 0 ∧
      Q (waveCurrent (ψ y)) = scalarDensity (ψ y) ^ 2) (n : ℝ) :
    DiracMatrixA n 1 p (fun y => p⁻¹ • (q • a y +
      ((m - n) / scalarDensity (ψ y)) • waveCurrent (ψ y))) ψ := by
  rw [same_spinor_iff e]
  intro y
  dsimp only
  rw [smul_inv_smul₀ hp, sub_add_cancel_left]
  by_cases z : waveCurrent (ψ y) 0 = 0
  · simp [density_zero z, waveCurrent]
  obtain ⟨hs, hg⟩ := h y z
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, hg, sub_self, mul_zero, true_and]
  constructor
  · field_simp
    ring
  · intro i
    ring

/-- With the same charge and potential, one nonzero event
is sufficient for uniqueness. -/
theorem fixed_potential_mass (e : DiracMatrixA m 1 q a ψ) (f : DiracMatrixA n 1 q a ψ)
    (pos : 0 < waveCurrent (ψ x) 0) : m = n :=
  same_scalar_potential_mass e f pos rfl

theorem source_examples :
    let u : Col := ![1,0,0,0]
    columnSource 1 0 u = u ∧ columnSource 1 (-basis 0) u = 0 ∧ u ≠ 0 := by
  intro u
  have eq : β₀.mulVec u = u := by
    funext i
    fin_cases i <;> simp [u, β₀, CorrelationCircle.B, standardCoeffs, Matrix.mulVec,
      dotProduct, Fin.sum_univ_four]
  refine ⟨?_, ?_, fun z => ?_⟩
  · simp [columnSource_expand, eq]
  · simp [columnSource_expand, Fin.sum_univ_four, eq, η, basis, current_entries]
  · exact one_ne_zero (congrFun z 0)

end Zitter.SelfField
