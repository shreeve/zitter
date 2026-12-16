/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.StationaryDirection
import Zitter.StaticRigidity

/-!
# Excluding a constant source ratio for a stationary Dirac current

When the first derivative test is silent at every occupied event
of a nowhere-zero solution, the density determines a signed unit
direction. Its response under the Maxwell operator cannot simply
be a multiple of the current on a whole spatial slice.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
variable {ψ φ : Spinor} {a b : Pot} {q p m n : ℝ} {x : Spacetime}
variable {t d c : ℝ} {y : Space}

/-- On any one time slice of finite total number the normalized
response cannot be a single constant times j. Time independence
is required only of the four-current. This is a theorem about
solutions, with no existence assumption beyond the hypotheses. -/
theorem stationary_source_not_proportional
    (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hq : q ≠ 0)
    (static : ∀ z (r : ℝ), waveCurrent (ψ (z + r • basis 0)) = waveCurrent (ψ z))
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0))
    (hs : ∀ z, scalarDensity (ψ z) ≠ 0)
    (sq : ∀ z, Q (waveCurrent (ψ z)) = scalarDensity (ψ z) ^ 2)
    (d : ℝ) :
    ¬ ∀ y, fieldCurrent (massDirection ∘ densityMatrix ∘ ψ) (slice t y) =
      d • waveCurrent (ψ (slice t y)) := by
  intro prop
  obtain ⟨u,hu,ht,qu,ju,b,_,ub⟩ := stationary_direction hψ static hs sq
  let f (y : Space) := u (slice t y) 0
  let V (i : Fin 3) (y : Space) := u (slice t y) i.succ
  let S (y : Space) := |scalarDensity (ψ (slice t y))|
  have hS (y) : 0 < S y := abs_pos.mpr (hs _)
  have h (i) : ContDiff ℝ 2 (fun y => u (slice t y) i) := (contDiff_pi.mp hu i).comp (slice_two t)
  have j₀ (y) : S y * f y = waveCurrent (ψ (slice t y)) 0 :=
    (congrFun (ju _) 0).symm
  have j (i : Fin 3) : (fun y => S y * V i y) =
      fun y => waveCurrent (ψ (slice t y)) i.succ :=
    funext fun y => (congrFun (ju _) i.succ).symm
  have hp (y) : 0 ≤ f y :=
    nonneg_of_mul_nonneg_right ((j₀ y).symm ▸ density_nonneg _) (hS y)
  have unit (y) : f y ^ 2 = 1 + ∑ k, V k y ^ 2 := by
    have w := qu (slice t y)
    rw [Q_apply] at w
    simp only [Fin.sum_univ_three, V,f,show (0:Fin 3).succ = 1 from rfl,
      show (1:Fin 3).succ = 2 from rfl,show (2:Fin 3).succ = 3 from rfl]
    linarith
  have hd : ContDiff ℝ 2 (massDirection ∘ densityMatrix ∘ ψ) :=
    contDiff_iff_contDiffAt.mpr fun x => massDirection_smooth hψ (hs x)
  have e (y) : fieldCurrent u (slice t y) = (b*d) • waveCurrent (ψ (slice t y)) := by
    have z := fieldCurrent_combination hd hd b 0 (slice t y)
    rw [zero_smul,add_zero,zero_smul,add_zero,prop,smul_smul] at z
    rw [ub]
    exact z
  have gauss (y) : spatialLaplacian f y = -(b*d) * (S y * f y) := by
    rw [j₀, show spatialLaplacian f y = _ from static_field_gauss hu ht t y,e]
    simp only [Pi.smul_apply,smul_eq_mul,neg_mul]
  have amp (k y) : ∑ l, pd (fun z => pd (V k) l z - pd (V l) k z) l y =
      -(b*d) * (S y * V k y) := by
    have z := static_field_ampere hu ht t k y
    rw [e] at z
    simp only [Pi.smul_apply,smul_eq_mul] at z
    rw [show S y * V k y = _ from congrFun (j k) y,neg_mul]
    exact z
  have hJ (i) : ContDiff ℝ 1 (fun y => S y * V i y) := by
    rw [j]
    exact (smooth_current i.succ).comp ((hψ.of_le (by decide)).comp (smooth_slice t))
  have int (i) : Integrable (fun y => S y * V i y) := by
    rw [j]
    exact current_component_integrable hψ.continuous hi i
  have div (y) : ∑ i, pd (fun z => S z * V i z) i y = 0 := by
    simp only [j]
    exact stationary_solenoidal eq hψ static t y
  have int₀ : Integrable (fun y => S y * f y) := by simpa only [j₀] using hi
  have z := (static_current_rigidity (h 0) (fun i => h i.succ) unit gauss amp
    hS hp int₀ hJ int div).2.2
  obtain ⟨i,y,w⟩ := stationary_must_flow eq src ha hψ hq static hs sq t
  exact w ((congrFun (j i) y).symm.trans (mul_eq_zero_of_right _ (z i y)))


/-- Fix the density component at any chosen reference point.
Some component somewhere on the same slice gives an independent
equation. The two events need not coincide. -/
theorem stationary_source_rank
    (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hq : q ≠ 0)
    (static : ∀ z (r : ℝ), waveCurrent (ψ (z + r • basis 0)) = waveCurrent (ψ z))
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0))
    (hs : ∀ z, scalarDensity (ψ z) ≠ 0)
    (sq : ∀ z, Q (waveCurrent (ψ z)) = scalarDensity (ψ z) ^ 2)
    (u : Space) :
    let D := densityMatrix ∘ ψ
    let J := matrixCurrent ∘ D
    let C := fieldCurrent (massDirection ∘ D)
    let x := slice t u
    ∃ y : Space, ∃ j : Fin 4,
      J x 0 * C (slice t y) j - J (slice t y) j * C x 0 ≠ 0 := by
  intro D J C x
  by_contra! h
  have k (z) : J z = waveCurrent (ψ z) := density_current _
  have nz : J x 0 ≠ 0 := by rw [k]; exact scalar_density_nonzero (hs _)
  apply stationary_source_not_proportional eq src ha hψ hq static hi hs sq (C x 0 / J x 0)
  intro y
  funext j
  change C (slice t y) j = _
  rw [← k,Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff nz]
  linarith [h y j]

end Zitter.SelfField
