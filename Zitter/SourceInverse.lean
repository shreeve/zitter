/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.FieldInverse

/-!
# Recovering a mass from the density and Maxwell's equation

Divergence of the field identity cancels the unknown potential.
The remaining coefficient is the Maxwell operator applied to j/σ.
It may vanish, so the formula keeps that condition explicit.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
variable {ψ φ : Spinor} {a b : Pot} {q p m n : ℝ} {x : Spacetime}
variable {c : Pot} {i j k : Fin 4}

/-- Maxwell operator with upper output index, acting on the
four-potential. No Lorenz condition is built into the operator. -/
def fieldCurrent (a : Pot) (x : Spacetime) : Spacetime :=
  fun j => η j * ∑ i, η i * firstD (strength a i j) i x

theorem MaxwellSource.fieldCurrent_eq (src : MaxwellSource q a ψ) (ha : ContDiff ℝ 2 a)
    (x : Spacetime) : fieldCurrent a x = q • waveCurrent (ψ x) := by
  have e (i j : Fin 4) : firstD (strength a i j) i x = dStrength a i i j x :=
    (first_line ((smooth_strength ha i j).differentiable one_ne_zero) x i).unique
      (strength_line ha x i i j)
  funext j
  simp only [fieldCurrent, e, src.divergence ha, Pi.smul_apply, smul_eq_mul]
  linear_combination q * waveCurrent (ψ x) j * η_mul_self j

theorem smooth_strength_at (ha : ContDiffAt ℝ 2 a x) (i j : Fin 4) :
    ContDiffAt ℝ 1 (strength a i j) x := by
  have e (l : Fin 4) : ContDiffAt ℝ 1 (firstD a l) x :=
    (ha.fderiv_right (by decide : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffAt_const
  unfold strength
  exact (contDiffAt_const.mul (contDiffAt_pi.mp (e i) j)).sub
    (contDiffAt_const.mul (contDiffAt_pi.mp (e j) i))

/-- The strength identity alone suffices locally. It guarantees
that the left field tensor has the required first derivatives
even if a is only known through less regular phase coordinates. -/
theorem fieldCurrent_linear (hb : ContDiffAt ℝ 2 b x) (hc : ContDiffAt ℝ 2 c x)
    (h : ∀ᶠ y in 𝓝 x, ∀ i j, strength a i j y =
      q * strength b i j y + m * strength c i j y) :
    fieldCurrent a x = q • fieldCurrent b x + m • fieldCurrent c x := by
  have e (i j : Fin 4) : firstD (strength a i j) i x =
      q * firstD (strength b i j) i x + m * firstD (strength c i j) i x := by
    have v : strength a i j =ᶠ[𝓝 x] fun y => q * strength b i j y + m * strength c i j y :=
      h.mono fun _ r => r i j
    have db := (smooth_strength_at hb i j).differentiableAt one_ne_zero
    have dc := (smooth_strength_at hc i j).differentiableAt one_ne_zero
    rw [firstD, v.fderiv_eq]
    exact (hasDerivAt_partial ((db.const_mul q).add (dc.const_mul m)) i).unique
      (((hasDerivAt_partial db i).const_mul q).add ((hasDerivAt_partial dc i).const_mul m))
  funext j
  simp only [fieldCurrent, e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem fieldCurrent_combination (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (p m : ℝ) (x : Spacetime) :
    fieldCurrent (p • a + m • b) x = p • fieldCurrent a x + m • fieldCurrent b x := by
  refine fieldCurrent_linear ha.contDiffAt hb.contDiffAt (Eventually.of_forall fun y i j => ?_)
  have fa := ha.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0) y
  have fb := hb.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0) y
  rw [strength_add_at (fa.const_smul p) (fb.const_smul m), strength_const_smul_at fa,
    strength_const_smul_at fb]

/-- Apply Maxwell's operator to the phase-independent field
identity. Only C² regularity of a solution is required. -/
theorem chart_current (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 2 ψ)
    (ha : ContDiff ℝ 2 a) (hs : scalarDensity (ψ x) ≠ 0) (hk : ψ x k ≠ 0) :
    fieldCurrent (chartPotential (densityMatrix ∘ ψ) k) x =
      q • fieldCurrent a x + m • fieldCurrent (massDirection ∘ densityMatrix ∘ ψ) x := by
  apply fieldCurrent_linear ha.contDiffAt (massDirection_smooth hψ hs)
  filter_upwards [scalar_component_patch hψ.continuous hs hk] with y hy
  exact chart_field eq hψ (ha.differentiable (by decide)) hy.1 hy.2

/-- A coefficient identity involving only density data, m and q².
This form also covers the case of zero coefficient. -/
theorem density_source_identity (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (hψ : ContDiff ℝ 2 ψ) (ha : ContDiff ℝ 2 a)
    (hs : scalarDensity (ψ x) ≠ 0) (hk : ψ x k ≠ 0) :
    fieldCurrent (chartPotential (densityMatrix ∘ ψ) k) x =
      (q ^ 2) • matrixCurrent (densityMatrix (ψ x)) +
      m • fieldCurrent (massDirection ∘ densityMatrix ∘ ψ) x := by
  rw [chart_current eq hψ ha hs hk, src.fieldCurrent_eq ha, smul_smul, sq, density_current]

/-- A local mass measurement for a self-consistent wave. The data
side requires the density matrix near x and the squared charge.
There is no division by a quantity assumed to be nonzero from the
Dirac equation alone. -/
theorem self_field_mass (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (hψ : ContDiff ℝ 2 ψ) (ha : ContDiff ℝ 2 a)
    (hs : scalarDensity (ψ x) ≠ 0) (hk : ψ x k ≠ 0)
    (g : fieldCurrent (massDirection ∘ densityMatrix ∘ ψ) x j ≠ 0) :
    (fieldCurrent (chartPotential (densityMatrix ∘ ψ) k) x j -
      q ^ 2 * matrixCurrent (densityMatrix (ψ x)) j) /
      fieldCurrent (massDirection ∘ densityMatrix ∘ ψ) x j = m := by
  rw [density_source_identity eq src hψ ha hs hk, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, add_sub_cancel_left, mul_div_cancel_right₀ _ g]

/-- If the Maxwell response of j/σ and the number current are
not parallel, two components of one local identity give both
the mass and the squared charge. Neither parameter is an input
to either quotient. -/
theorem mass_and_charge (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (hψ : ContDiff ℝ 2 ψ) (ha : ContDiff ℝ 2 a)
    (hs : scalarDensity (ψ x) ≠ 0) (hk : ψ x k ≠ 0) (i j : Fin 4) :
    let D := densityMatrix ∘ ψ
    let J := matrixCurrent (D x)
    let C := fieldCurrent (massDirection ∘ D) x
    let K := fieldCurrent (chartPotential D k) x
    let Δ := J i * C j - J j * C i
    Δ ≠ 0 →
      (J i * K j - J j * K i) / Δ = m ∧
      (K i * C j - K j * C i) / Δ = q ^ 2 := by
  intro D J C K Δ g
  have h : K = (q ^ 2) • J + m • C := density_source_identity eq src hψ ha hs hk
  rw [h, div_eq_iff g, div_eq_iff g]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Δ]
  constructor <;> ring

/-- The subtraction rule for two self-consistent solutions with
the same full density history, including unequal charges. -/
theorem same_matrix_source (e : DiracMatrixA m 1 q a ψ) (f : DiracMatrixA n 1 p b φ)
    (s : MaxwellSource q a ψ) (t : MaxwellSource p b φ)
    (hψ : ContDiff ℝ 2 ψ) (hφ : ContDiff ℝ 2 φ)
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (obs : densityMatrix ∘ ψ = densityMatrix ∘ φ) (hs : scalarDensity (ψ x) ≠ 0) :
    (p ^ 2 - q ^ 2) • waveCurrent (ψ x) =
      (m - n) • fieldCurrent (massDirection ∘ densityMatrix ∘ ψ) x := by
  obtain ⟨l, hl⟩ := scalar_component_exists hs
  obtain ⟨v, _, r⟩ := same_matrix_data obs x
  have u := density_source_identity e s hψ ha hs hl
  have w := density_source_identity f t hφ hb (v ▸ hs) ((r l).mp hl)
  rw [← obs, show densityMatrix (φ x) = _ from (congrFun obs x).symm, Function.comp_apply] at w
  rw [density_current] at u w
  rw [u] at w
  linear_combination (norm := module) -w

/-- With the magnitude of the charge fixed, different masses
require the Maxwell operator on j/σ to vanish on every occupied
patch. No relation between the two phases or fields is assumed. -/
theorem unequal_mass_vacuum (e : DiracMatrixA m 1 q a ψ) (f : DiracMatrixA n 1 p b φ)
    (s : MaxwellSource q a ψ) (t : MaxwellSource p b φ)
    (hψ : ContDiff ℝ 2 ψ) (hφ : ContDiff ℝ 2 φ)
    (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (obs : densityMatrix ∘ ψ = densityMatrix ∘ φ) (charge : p ^ 2 = q ^ 2)
    (ne : m ≠ n) (hx : waveCurrent (ψ x) 0 ≠ 0) :
    scalarDensity (ψ x) ≠ 0 ∧ Q (waveCurrent (ψ x)) = scalarDensity (ψ x) ^ 2 ∧
    fieldCurrent (massDirection ∘ densityMatrix ∘ ψ) x = 0 := by
  have h : ¬(scalarDensity (ψ x) = 0 ∨ Q (waveCurrent (ψ x)) ≠ scalarDensity (ψ x) ^ 2) :=
    fun v => ne (density_jet_unique_mass e f ⟨hx,v⟩ (congrFun obs x)
      (congrFun (congrArg densityJet obs) x))
  push Not at h
  have w := same_matrix_source e f s t hψ hφ ha hb obs h.1
  rw [charge, sub_self, zero_smul] at w
  exact ⟨h.1, h.2, (smul_eq_zero.mp w.symm).resolve_left (sub_ne_zero.mpr ne)⟩

end Zitter.SelfField
