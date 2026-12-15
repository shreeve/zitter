/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PlanarWave

/-!
# The source in the stationary sheet

The scalar and vector equations have respectively the local density
and the transverse current of this very spinor on the right. There is
no external source. The wave is constant on planes and is deliberately
not a normalizable one-particle state.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev State := Fin 6 → ℝ
variable {m q s : ℝ} {u : ℝ → State}

private def slope (q : ℝ) (z : State) : Spacetime :=
  ![-(z 4 + z 5) / (2*q), 0, (z 5 - z 4) / (2*q), 0]

private theorem first_potential (d : HasDerivAt u (planarSystem m q (u s)) s) :
    HasDerivAt (planarPotential q ∘ u) (slope q (u s)) s := by
  obtain ⟨_,_,p,l,_⟩ := planar_components d
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (p.add l).neg.div_const _
  · exact hasDerivAt_const _ _
  · exact (l.sub p).div_const _
  · exact hasDerivAt_const _ _

private theorem second_potential (hq : q ≠ 0)
    (d : HasDerivAt u (planarSystem m q (u s)) s) :
    HasDerivAt (slope q ∘ u) ((-q) • waveCurrent (planarColumn (u s))) s := by
  obtain ⟨_,_,_,_,p,l⟩ := planar_components d
  rw [planar_current]
  apply hasDerivAt_pi.mpr
  intro i
  simp only [Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · convert (p.add l).neg.div_const (2*q) using 1
    · rfl
    change -q * ((u s 0 ^ 2 + u s 1 ^ 2) / 2) = _
    field_simp
    ring
  · change HasDerivAt (fun _ : ℝ => (0:ℝ)) (-q * 0) s
    rw [mul_zero]
    exact hasDerivAt_const _ _
  · convert (l.sub p).div_const (2*q) using 1
    · rfl
    change -q * ((u s 1 ^ 2 - u s 0 ^ 2) / 2) = _
    field_simp
    ring
  · change HasDerivAt (fun _ : ℝ => (0:ℝ)) (-q * 0) s
    rw [mul_zero]
    exact hasDerivAt_const _ _

/-- All four sourced Maxwell equations, including the Lorenz condition. -/
theorem planar_maxwell (hq : q ≠ 0) (d : ∀ y, HasDerivAt u (planarSystem m q (u y)) y) :
    MaxwellSource q (fun y => planarPotential q (u (y 1))) (fun y => planarColumn (u (y 1))) := by
  refine ⟨fun i y => basis i 1 • slope q (u (y 1)),fun y => ?_⟩
  refine ⟨_,fun i => ⟨planar_line (first_potential (d (y 1))) i,
    (planar_line (second_potential hq (d (y 1))) i).const_smul (basis i 1)⟩,?_,?_⟩
  · simp [basis, Fin.sum_univ_four, slope]
  · simp [basis, Fin.sum_univ_four, η]

theorem planar_regular (hu : ContDiff ℝ 2 u) (q : ℝ) :
    ContDiff ℝ 2 (fun y : Spacetime => planarColumn (u (y 1))) ∧
    ContDiff ℝ 2 (fun y : Spacetime => planarPotential q (u (y 1))) := by
  have h := hu.comp (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 1)
  exact ⟨planar_column_smooth.comp h,(planar_potential_smooth q).comp h⟩

theorem planar_no_field (hu : ContDiff ℝ 2 u) (p : u 0 4 = 0) (l : u 0 5 = 0)
    (d : HasDerivAt u (planarSystem m q (u 0)) 0) (i j : Fin 4) :
    strength (fun y => planarPotential q (u (y 1))) i j 0 = 0 := by
  have h := (planar_regular hu q).2.differentiable (by decide)
  have e : slope q (u 0) = 0 := by
    funext r
    fin_cases r <;> simp [slope,p,l]
  have a (r) : firstD (fun y => planarPotential q (u (y 1))) r 0 = 0 := by
    have w := (first_line h 0 r).unique (planar_line (x := 0) (first_potential d) r)
    rw [w,Pi.zero_apply,e,smul_zero]
  simp [strength,a]

/-- The sheet occupies every transverse plane in a neighborhood of
the center. Its number density has no finite integral on a time slice. -/
theorem planar_not_integrable (hu : Continuous u) (h : u 0 0 ≠ 0) :
    ¬ Integrable (fun y : Fin 3 → ℝ => waveCurrent (planarColumn (u (y 0))) 0) := by
  let f (r : ℝ) := (u r 0 ^ 2 + u r 1 ^ 2) / 2
  have cf : Continuous f := by unfold f; fun_prop
  have pos : 0 < f 0 := by
    unfold f
    exact div_pos (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)) two_pos
  intro a
  simp_rw [planar_current] at a
  change Integrable (fun y : Fin 3 → ℝ => f (y 0)) at a
  have b := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
    |>.integrable_comp_of_integrable a
  have c : Integrable (fun y : ℝ × (Fin 2 → ℝ) => f y.1) (volume.prod volume) := by
    simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Function.comp_def, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.insertNth_apply_same] using! b
  have e : f =ᵐ[volume] (fun _ => (0:ℝ)) := by
    filter_upwards [c.prod_right_ae] with r hr
    exact (integrable_const_iff.mp hr).resolve_right
      (not_isFiniteMeasure_iff.mpr (by simp))
  exact pos.ne' (congrFun (Measure.eq_of_ae_eq e cf continuous_const) 0)

end Zitter.SelfField
