/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundReplace
import Zitter.BoundMagneticSupport

/-!
# Two ways to move a compact piece at fixed energy
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z B E G u v t : ℝ} {μ ν ω : Measure ℝ≥0}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ω]

variable {H A : ℝ≥0}

theorem cancel_background (e : ω + μ = ω + ν) : μ = ν := by
  apply shells_injective
  intro r hr
  have y := congrArg (fun ξ => shells ξ r) e
  rwa [add_field _ _ hr, add_field _ _ hr, add_right_inj] at y

omit [IsFiniteMeasure μ] in
theorem inner_atom_order (h : ν.real univ = μ.real univ) (p : 0 < μ.real univ)
    (ω : Measure ℝ≥0) [IsFiniteMeasure ω] (r : ℝ) (hr : 0 < r) :
    shells (ω + singleShell (μ.real univ) 0) r ≤ shells (ω + ν) r := by
  rw [add_field _ _ hr, add_field _ _ hr, add_le_add_iff_left, singleShell, shells_atom _ p hr,
    ← h]
  exact (shells_above_point ν r hr).1

theorem outer_atom_order (u : ∀ᵐ R ∂μ, R < H)
    (ω : Measure ℝ≥0) [IsFiniteMeasure ω] (r : ℝ) (hr : 0 < r) :
    shells (ω + μ) r ≤ shells (ω + singleShell (μ.real univ) H) r := by
  rw [add_field _ _ hr, add_field _ _ hr, add_le_add_iff_left,
    shells, shells, single_eval measureReal_nonneg, neg_le_neg_iff]
  have k : (∫ _x : ℝ≥0, (max r (H : ℝ))⁻¹ ∂μ) ≤ ∫ R : ℝ≥0, (max r (R : ℝ))⁻¹ ∂μ := by
    apply integral_mono_ae (integrable_const _) (shell_int μ hr)
    filter_upwards [u] with x hx
    exact inv_anti₀ (hr.trans_le (le_max_left _ _))
      (max_le_max_left _ (show (x : ℝ) ≤ H from hx.le))
  rwa [integral_const, smul_eq_mul] at k

/-- Replace a submeasure by either a single shell or a split between
the center and H. The rest of the charge need not have compact support. -/
theorem two_replacements (hm : 0 < m)
    (hz : 0 < (ω + μ).real univ) (hu : (ω + μ).real univ < 1)
    (p : 0 < μ.real univ) (v : 0 < (H : ℝ)) (u : ∀ᵐ R ∂μ, R < H)
    (d : ∀ R, μ ≠ singleShell (μ.real univ) R) :
    (orbital (ω + singleShell (μ.real univ) 0) m).E < (orbital (ω + μ) m).E ∧
    (∃ S : ℝ≥0, S ≤ H ∧ (orbital (ω + singleShell (μ.real univ) S) m).E = (orbital (ω + μ) m).E) ∧
    ∃ w ∈ Ioc 0 (μ.real univ),
      (orbital (ω + endpoints (μ.real univ) w H) m).E = (orbital (ω + μ) m).E := by
  let z := μ.real univ
  let F := fun r : ℝ => ω + singleShell z r.toNNReal
  let G := fun w : ℝ => ω + endpoints z w H
  have e (A : ℝ≥0) := replace_total (ω := ω) (single_total p.le A)
  have f := orbital_spec (ω + μ) hm hz hu
  have g := orbital_spec (ω + singleShell z H) hm (by rwa [e H]) (by rwa [e H])
  have a := strict_field_order hm (by rwa [e 0]) (by rwa [e 0]) (e 0).symm
    (inner_atom_order rfl p ω) (fun h => d _ (cancel_background h.symm))
  have b := f.potential_order g (outer_atom_order u ω)
  have c : ContinuousOn (fun x => (orbital (F x) m).E) (Icc (0 : ℝ) H) := by
    apply field_continuous F hm hz hu (fun x _ => e x.toNNReal)
    intro r hr
    apply ContinuousOn.congr (f := fun x : ℝ => shells ω r + -(z * (max r x)⁻¹))
    · exact continuousOn_const.add (continuousOn_const.mul
        (((continuousOn_const (c := r)).sup continuousOn_id).inv₀ (fun x _ =>
          (hr.trans_le (le_max_left _ _)).ne'))).neg
    intro x hx
    dsimp only [F]
    rw [add_field _ _ hr, simple_potential p hx.1]
  have k : ContinuousOn (fun w => (orbital (G w) m).E) (Icc 0 z) := by
    apply field_continuous (S := Icc (0 : ℝ) z) G hm hz hu
      (fun _ h => replace_total (endpoints_total h.1 h.2 _))
    intro r hr
    apply ContinuousOn.congr (f := fun w => shells ω r + -((z - w) * r⁻¹ + w * (max r (H : ℝ))⁻¹))
    · fun_prop
    intro x hx
    dsimp only [G]
    rw [add_field _ _ hr, endpoints_potential hx.1 hx.2 H hr]
  obtain ⟨S, hS, vS⟩ := intermediate_value_Icc v.le c
    (show (orbital (ω + μ) m).E ∈ Icc (orbital (F 0) m).E (orbital (F H) m).E by
      simpa only [F, Real.toNNReal_zero, Real.toNNReal_coe, mem_Icc] using And.intro a.le b)
  have x : G 0 = ω + singleShell z 0 := by simp [G, endpoints, singleShell]
  have y : G z = ω + singleShell z H := by simp [G, endpoints, singleShell]
  obtain ⟨w, hw, vw⟩ := intermediate_value_Icc p.le k
    (show (orbital (ω + μ) m).E ∈ Icc (orbital (G 0) m).E (orbital (G z) m).E by
      rw [x, y]; exact ⟨a.le, b⟩)
  refine ⟨a, ⟨S.toNNReal, ?_, vS⟩, w, ⟨hw.1.lt_of_ne ?_, hw.2⟩, vw⟩
  · exact Real.toNNReal_le_iff_le_coe.mpr hS.2
  intro i
  change (orbital (G w) m).E = _ at vw
  rw [← i, x] at vw
  exact a.ne vw

end Zitter.BoundElectron
