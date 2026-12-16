/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainNecessity
import Zitter.ChainBands
import Zitter.ChainWitness

/-!
# When a polynomial cannot eliminate cancellation

No nonzero polynomial multiplier of degree at most one below the
insertion count can remove the signs at powers six through ten or
from twelve onwards. This obstruction concerns the signed integral
after summing the lepton species.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Mixed
open Cut


open Polynomial Chebyshev

variable {u w v x α : ℝ} {n : ℕ}
variable (hu : u ∈ Icc (0.00483633159 : ℝ) 0.00483633181)
  (hw : w ∈ Icc (0.000287566 : ℝ) 0.000287604)

variable {p : ℝ[X]}

/-- An almost-everywhere sign condition forces the corresponding
polynomial product to be nonnegative at every interior point. -/
theorem pointwise (hα : 0 < α)
    (sign : ∀ᵐ v ∂volume.restrict (Icc (0 : ℝ) 1),
      0 ≤ p.eval v * spectrum (leptons hu hw) α (n + 1) v) :
    ∀ v ∈ Ioo (0 : ℝ) (1 / 4), 0 ≤ p.eval v *
      (U ℝ n).eval (phase (combined (leptons hu hw) α) v) := by
  let f := combined (leptons hu hw) α
  let G (v : ℝ) := p.eval v * (U ℝ n).eval (phase f v)
  have h : ContinuousOn G (Ioo 0 (1 / 4)) :=
    p.continuous.continuousOn.mul ((U ℝ n).continuous.comp_continuousOn (phase_cont hu hw hα))
  have sub : Ioo (0:ℝ) (1 / 4) ⊆ Icc 0 1 :=
    fun _ m => ⟨m.1.le,by linarith [m.2]⟩
  have a : (fun v => |G v|) =ᵐ[volume.restrict (Ioo 0 (1 / 4))] G := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset sub sign] with v hv s
    have z : 0 < f v := positive hu hw hα hv
    have nz : face f v 1 ≠ 0 := by
      have e : 0 < (face f v 1).im := by rw [face_im]; exact mul_pos pi_pos z
      exact fun m => by simp [m] at e
    change 0 ≤ p.eval v * signed f (n + 1) v at s
    rw [signed_phase,mul_left_comm] at s
    exact abs_of_nonneg (nonneg_of_mul_nonneg_right s
      (mul_pos z (pow_pos (norm_pos_iff.mpr nz) _)))
  intro v hv
  exact (abs_eq_self.mp (Measure.eqOn_open_of_ae_eq a isOpen_Ioo h.abs h hv))

/-- If any Chebyshev level is crossed backwards, no nonzero
polynomial of degree ≤ n can remove cancellation for power n + 1. -/
theorem impossible (hα : 0 < α) (nz : p ≠ 0) (deg : p.natDegree ≤ n)
    {s t c : ℝ} (hc : c ∈ levels n) (hs : 0 < s) (ht : t < 1 / 4) (le : s < t)
    (l : project (ratio (u ^ 2) (w ^ 2) s) < c)
    (r : c < project (ratio (u ^ 2) (w ^ 2) t)) :
    ¬ ∀ᵐ v ∂volume.restrict (Icc (0 : ℝ) 1),
      0 ≤ p.eval v * spectrum (leptons hu hw) α (n + 1) v := by
  obtain ⟨a,b⟩ := phase_ends hu hw hα
  have x := phase_ratio hu hw hα (show s ∈ Ioo (0:ℝ) (1 / 4) from ⟨hs,le.trans ht⟩)
  have y := phase_ratio hu hw hα (show t ∈ Ioo (0:ℝ) (1 / 4) from ⟨hs.trans le,ht⟩)
  intro sign
  exact obstruction (phase_cont hu hw hα) a b hc hs ht le (x.trans_lt l) (r.trans_eq y.symm)
    nz deg (pointwise hu hw hα sign)

/-- A uniform negative result, including power ten via the tau cut.
No normalization restriction on p, except that it is not zero. -/
theorem no_multiplier (hα : 0 < α) (h : 5 ≤ n) (except : n ≠ 10)
    (nz : p ≠ 0) (deg : p.natDegree ≤ n) :
    ¬ ∀ᵐ v ∂volume.restrict (Icc (0 : ℝ) 1),
      0 ≤ p.eval v * spectrum (leptons hu hw) α (n + 1) v := by
  have hd := (mass_box hu hw).1
  have he := tau_box hw
  by_cases eq : n = 9
  · subst n
    obtain ⟨c,a,b,j⟩ := tau_level
    obtain ⟨l,r⟩ := tau_window hd he
    exact impossible hu hw hα nz deg a (s := 0.000000014) (t := 0.000000032)
      (by norm_num) (by norm_num) (by norm_num)
      ((project_mono l).trans b) (j.trans (project_mono r))
  obtain ⟨c,a,b,j⟩ := muon_level h (by omega)
  obtain ⟨l,r⟩ := muon_window hd he
  exact impossible hu hw hα nz deg a (s := 0.0000042) (t := 0.00001)
    (by norm_num) (by norm_num) (by norm_num)
      ((project_mono l).trans b) (j.trans (project_mono r))

end Mixed

end Zitter.BubbleChain
