/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.MomentumVirial

/-!
# A travelling pulse tests the confinement hypothesis

The tensor of a smooth beam of null dust is conserved and traceless.
At each time it has compact support and finite positive energy. It
satisfies both L¹ bounds but violates the tail condition. This example
tests the tensor argument only, with no coupled wave equation assumed.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Filter Topology

private def axis : Space := Pi.single 0 1

private def moving (f : Space → ℝ) (t : ℝ) (x : Space) := f (x + (-t) • axis)

private theorem moving_slab {f : Space → ℝ} (hf : Continuous f) (hi : Integrable f)
    (P : ℝ) : Integrable (fun z => moving f z.1 z.2) (slab P) := by
  have c : Continuous (fun z : ℝ × Space => moving f z.1 z.2) := by
    unfold moving
    fun_prop
  unfold slab
  rw [integrable_prod_iff c.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun t => hi.comp_add_right _, ?_⟩
  have e (t : ℝ) : (∫ x, ‖moving f t x‖) = ∫ x, ‖f x‖ :=
    integral_add_right_eq_self (fun y => ‖f y‖) ((-t) • axis)
  simp only [e]
  exact integrable_const _

private theorem moving_pd {f : Space → ℝ} (hf : ContDiff ℝ 1 f)
    (t : ℝ) (i : Fin 3) (x : Space) : pd (moving f t) i x = moving (pd f i) t x := by
  have h := ((hf.differentiable one_ne_zero) (x + (-t) • axis)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).add_const ((-t) • axis))
  change fderiv ℝ (f ∘ (fun y => id y + (-t) • axis)) x (Pi.single i 1) = _
  rw [h.fderiv]
  rfl

private theorem moving_dt {f : Space → ℝ} (hf : ContDiff ℝ 1 f) (t : ℝ) (x : Space) :
    dt (moving f) t x = -moving (pd f 0) t x := by
  have s : Localized Set.univ (moving f) := by
    refine ⟨?_, fun _ y hy => absurd (Set.mem_univ y) hy⟩
    unfold moving
    fun_prop
  have l : HasDerivAt (fun r : ℝ => x + (-r) • axis) (-axis) t := by
    simpa using ((hasDerivAt_id' t).neg.smul_const axis).const_add x
  have h := ((hf.differentiable one_ne_zero) (x + (-t) • axis)).hasFDerivAt.comp_hasDerivAt t l
  rw [map_neg] at h
  exact s.dt_eq h

private theorem moving_decay {f : Space → ℝ} (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) : Decaying (moving f) := by
  have hi := hf.continuous.integrable_of_hasCompactSupport (μ := volume) hs
  have hd (k) := (continuous_pd hf k).integrable_of_hasCompactSupport (μ := volume)
    (hasCompactSupport_pd hs k)
  refine ⟨?_, fun t => hi.comp_add_right _, ?_, fun P _ => moving_slab hf.continuous hi P, ?_⟩
  · unfold moving
    fun_prop
  · intro t k
    rw [funext (moving_pd hf t k)]
    exact (hd k).comp_add_right _
  · intro P _
    simp only [moving_dt hf]
    exact (moving_slab (continuous_pd hf 0) (hd 0) P).neg

private def dust (f : Space → ℝ) : Tensor := fun i j =>
  if (i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) then moving f else fun _ _ => 0

private theorem dust_conserved {f : Space → ℝ} (hf : ContDiff ℝ 1 f) :
    Conserved (dust f) := by
  intro j t x
  have zero (k) : pd (fun _ => 0) k x = 0 := by simp [pd]
  have dz : dt (fun _ _ => 0) t x = 0 := by simp [dt]
  fin_cases j <;>
    simp [dust, Fin.sum_univ_three, moving_pd hf, moving_dt hf, zero, dz]

/-- Even compact support on each slice, positive energy, conservation
and tracelessness permit a travelling pulse. The two uniform bounds
hold and the sublinear tail condition fails. The change of the signed
momentum moment grows linearly in the elapsed time. -/
theorem travelling_virial :
    ∃ (T : Tensor) (E : ℝ), (∀ i j, Decaying (T i j)) ∧ Conserved T ∧ Traceless T ∧
      (∀ t, HasCompactSupport (T 0 0 t)) ∧ 0 < E ∧ (∫ x, T 0 0 0 x) = E ∧
      (∀ P : ℝ, 0 < P → momentumChange T P ≤ 2 * E) ∧
      (∀ P : ℝ, 0 < P → diagonalSize T P = E * P) ∧
      (∀ P : ℝ, 0 < P → virialChange T P = P * E) ∧
      ¬ (∀ c : ℝ, 0 < c → Tendsto (fun P => outerStress T P (c*P) / P) atTop (𝓝 0)) := by
  let f : ContDiffBump (0 : Space) := ⟨1, 2, one_pos, one_lt_two⟩
  let E := ∫ x, f x
  have pos : 0 < E := f.integral_pos
  have hf : ContDiff ℝ 1 f := f.contDiff
  have mov := moving_decay hf f.hasCompactSupport
  have den (t : ℝ) : (∫ x, moving f t x) = E := integral_add_right_eq_self f _
  have hd (i j : Fin 4) : Decaying (dust f i j) := by
    unfold dust
    split
    · exact mov
    · exact of_compact (K := ∅) ⟨contDiff_const, fun _ _ _ => rfl⟩ isCompact_empty
  have hc := dust_conserved hf
  have ht : Traceless (dust f) := by
    intro t x
    simp [dust, Fin.sum_univ_three]
  have he : (∫ x, dust f 0 0 0 x) = E := den 0
  have change (P : ℝ) (_ : 0 < P) : momentumChange (dust f) P ≤ 2 * E := by
    have h (x) : |moving f P x - moving f 0 x| ≤ moving f P x + moving f 0 x :=
      abs_sub_le_iff.mpr ⟨by linarith [show 0 ≤ moving f 0 x from f.nonneg],
        by linarith [show 0 ≤ moving f P x from f.nonneg]⟩
    have w := integral_mono ((mov.space P).sub (mov.space 0)).abs
      ((mov.space P).add (mov.space 0)) (show _ ≤ _ from fun x => h x)
    simp only [Pi.add_apply, Pi.sub_apply, integral_add (mov.space P) (mov.space 0), den] at w
    simpa [momentumChange, dust, Fin.sum_univ_three, two_mul] using w
  have size (P : ℝ) (hp : 0 < P) : diagonalSize (dust f) P = E * P := by
    have z := slab_constant hp.le (mov.bulk P hp.le) (C := E) (fun t _ => den t)
    have nonneg (t x) : 0 ≤ moving f t x := f.nonneg
    simpa [diagonalSize, dust, Fin.sum_univ_three, abs_of_nonneg (nonneg _ _), mul_comm] using z
  refine ⟨dust f, E, hd, hc, ht, ?_, pos, he, change, size, ?_, ?_⟩
  · intro t
    exact f.hasCompactSupport.comp_homeomorph (Homeomorph.addRight ((-t) • axis))
  · intro P hp
    have hi (i : Fin 3) : Integrable (fun x : Space => x i *
        (dust f 0 i.succ P x - dust f 0 i.succ 0 x)) := by
      have cp (t) : HasCompactSupport (dust f 0 i.succ t) := by
        unfold dust
        split
        · exact f.hasCompactSupport.comp_homeomorph (Homeomorph.addRight ((-t) • axis))
        · exact HasCompactSupport.zero
      have c (t) : Continuous (dust f 0 i.succ t) :=
        (hd 0 i.succ).smooth.continuous.comp (continuous_const.prodMk continuous_id)
      exact ((continuous_apply i).mul ((c P).sub (c 0))).integrable_of_hasCompactSupport
        ((cp P).sub (cp 0)).mul_left
    have w (i : Fin 3) := component_virial hd hc hp i _ (hi i)
    unfold virialChange
    simp_rw [← w]
    have u := slab_constant hp.le (mov.bulk P hp.le) (C := E) (fun t _ => den t)
    simpa [dust, Fin.sum_univ_three] using u
  · intro tail
    have h := confined_traceless hd hc ht (by positivity : 0 < 2 * E) pos change
      (fun P hp => (size P hp).le) tail
    exact pos.ne' (he.symm.trans h)

/-- Even compact support on each slice, positive energy, conservation
and tracelessness permit a travelling pulse. The two uniform bounds
hold and the sublinear tail condition fails. -/
theorem travelling_stress :
    ∃ (T : Tensor) (E : ℝ), (∀ i j, Decaying (T i j)) ∧ Conserved T ∧ Traceless T ∧
      (∀ t, HasCompactSupport (T 0 0 t)) ∧ 0 < E ∧ (∫ x, T 0 0 0 x) = E ∧
      (∀ P : ℝ, 0 < P → momentumChange T P ≤ 2 * E) ∧
      (∀ P : ℝ, 0 < P → diagonalSize T P = E * P) ∧
      ¬ (∀ c : ℝ, 0 < c → Tendsto (fun P => outerStress T P (c*P) / P) atTop (𝓝 0)) := by
  obtain ⟨T, E, hd, hc, ht, cp, pos, he, change, size, _, tail⟩ := travelling_virial
  exact ⟨T, E, hd, hc, ht, cp, pos, he, change, size, tail⟩

end Zitter.SelfField
