/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.AlignedMaxwell
import Zitter.StrictSlab

/-!
# A finite slice cannot sustain full axial polarization

The sign may vary between components. Any positive value of the
density would extend constantly along an entire transverse line.
Continuity handles zeros and upgrades the almost-everywhere
conclusion of Fubini's theorem to all points.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
variable {ψ : Spinor} {a : Pot} {q m t : ℝ} {x : Spacetime}

private theorem flat_line {f : ℝ → ℝ} (hf : Continuous f) (hi : Integrable f)
    (flat : ∀ u, f u ≠ 0 → ∀ᶠ r : ℝ in 𝓝 0, f (u + r) = f u) (s : ℝ) : f s = 0 := by
  by_contra h
  let S := {u | f u = f s}
  have op : IsOpen S := isOpen_iff_mem_nhds.mpr fun u hu => by
    change f u = f s at hu
    have l : Tendsto (fun t : ℝ => t - u) (𝓝 u) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℝ => t - u) by fun_prop).tendsto u
    filter_upwards [l.eventually (flat u (hu.trans_ne h))] with t ht
    change f t = f s
    simpa only [add_sub_cancel, add_sub_cancel_left, add_sub_cancel_right, hu] using ht
  have all : S = univ := IsClopen.eq_univ ⟨isClosed_eq hf continuous_const, op⟩ ⟨s, rfl⟩
  have e : f = fun _ => f s := funext fun r => show r ∈ S by rw [all]; exact mem_univ _
  rw [e] at hi
  exact ((integrable_const_iff.mp hi).resolve_left h).measure_univ_lt_top.ne (by simp)

private theorem flat_space {f : Space → ℝ} (hf : Continuous f) (hi : Integrable f)
    (flat : ∀ y, f y ≠ 0 → ∀ᶠ r : ℝ in 𝓝 0, f (y + r • Pi.single 0 1) = f y)
    (x : Space) : f x = 0 := by
  let g (r : ℝ) (z : Fin 2 → ℝ) := f (Fin.cons (α := fun _ => ℝ) r z)
  have b := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
    |>.integrable_comp_of_integrable hi
  have j : Integrable (fun y : ℝ × (Fin 2 → ℝ) => g y.1 y.2) (volume.prod volume) := by
    simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Function.comp_def, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.insertNth_zero'] using! b
  have e : g (x 0) =ᵐ[volume] (fun _ => (0 : ℝ)) := by
    filter_upwards [j.prod_left_ae] with z hz
    have c : Continuous (fun u => g u z) := by
      apply hf.comp (f := fun u => Fin.cons (α := fun _ => ℝ) u z)
      rw [continuous_pi_iff]
      intro i
      cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ] <;> fun_prop
    apply flat_line c hz
    intro u hu
    filter_upwards [flat _ hu] with r hr
    have a : (Fin.cons (α := fun _ => ℝ) u z : Space) + r • Pi.single 0 1 =
        Fin.cons (α := fun _ => ℝ) (u + r) z := by
      funext i
      cases i using Fin.cases <;> simp
    rw [a] at hr
    exact hr
  have c : Continuous (g (x 0)) := by
    apply hf.comp (f := fun z => Fin.cons (α := fun _ => ℝ) (x 0) z)
    rw [continuous_pi_iff]
    intro i
    cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ] <;> fun_prop
  have w := congrFun (Measure.eq_of_ae_eq e c continuous_const) (Fin.tail x)
  simpa only [g, Fin.cons_self_tail] using! w

private theorem signed_patch (hψ : Continuous ψ) (hx : waveCurrent (ψ x) 0 ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, |axialCurrent (ψ y) 3| = waveCurrent (ψ y) 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ᶠ y in 𝓝 x, axialCurrent (ψ y) 3 = s * waveCurrent (ψ y) 0 := by
  have v : axialCurrent (ψ x) 3 ≠ 0 := abs_ne_zero.mp (h.self_of_nhds.trans_ne hx)
  have c : Continuous (fun z => axialCurrent (ψ z) 3) := (smooth_axial 1 3).continuous.comp hψ
  rcases v.lt_or_gt with l | l
  · refine ⟨-1, Or.inr rfl, ?_⟩
    filter_upwards [h, c.continuousAt.eventually (gt_mem_nhds l)] with z hz lz
    rw [← hz, abs_of_neg lz, neg_one_mul, neg_neg]
  refine ⟨1, Or.inl rfl, ?_⟩
  filter_upwards [h, c.continuousAt.eventually (lt_mem_nhds l)] with z hz lz
  rw [← hz, abs_of_pos lz, one_mul]

/-- On any slice with finite particle number, full absolute z polarization
in a spacetime neighborhood of each point forces the entire slice to
vanish. The sign need not be fixed and the neighborhoods can vary. -/
theorem aligned_slice_zero (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hm : m ≠ 0) (hq : q ≠ 0)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0))
    (h : ∀ y, ∀ᶠ z in 𝓝 (slice t y), |axialCurrent (ψ z) 3| = waveCurrent (ψ z) 0)
    (x : Space) : ψ (slice t x) = 0 := by
  apply density_zero
  refine flat_space ((current_continuous 0).comp (hψ.continuous.comp (smooth_slice t).continuous))
    hi ?_ x
  intro y hy
  obtain ⟨s, hs, he⟩ := signed_patch hψ.continuous hy (h y)
  have hv : ψ (slice t y) ≠ 0 := by
    intro e
    apply hy
    simp [Function.comp_def, e, waveCurrent]
  have d := aligned_density_flat eq src ha hψ hm hq hs he hv
    (k := (0 : Fin 3).succ) (Or.inl rfl)
  simpa only [Function.comp_def, slice_add_smul] using! d

end Zitter.SelfField
