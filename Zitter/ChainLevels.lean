/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainLate

/-!
# Which phase levels can the heavier thresholds cross?

The highest level needed for one through five insertions is cos(pi/5).
It lies below 0.81. Both heavy thresholds occur while the phase cosine
is higher. For the remainder of the cut it is nonincreasing.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Mixed
open Cut


variable {u w v x α : ℝ} {n : ℕ}
variable (hu : u ∈ Icc (0.00483633159 : ℝ) 0.00483633181)
  (hw : w ∈ Icc (0.000287566 : ℝ) 0.000287604)

theorem sum_density (α v : ℝ) :
    combined (leptons hu hw) α v = α/(3*π) * density (u^2) (w^2) v := by
  rw [combined,← Finset.mul_sum]
  congr 1
  change (∑ i : Fin 3, pair (![1,u^2,w^2] i) v) = _
  rw [Fin.sum_univ_three]
  rfl

theorem sum_real (α : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
    hilbert (combined (leptons hu hw) α) v = α/(3*π) * total (u^2) (w^2) v := by
  rw [combined_real _ _ hv]
  congr 1
  change (∑ i : Fin 3, hilbert (pair (![1,u^2,w^2] i)) v) = _
  rw [Fin.sum_univ_three]
  rfl

theorem positive (hα : 0 < α) (hv : v ∈ Ioo (0 : ℝ) (1 / 4)) :
    0 < combined (leptons hu hw) α v := by
  obtain ⟨a,b⟩ := mass_box hu hw
  rw [sum_density]
  exact mul_pos (by positivity) (density_pos a b hv)

theorem phase_ratio (hα : 0 < α) (hv : v ∈ Ioo (0 : ℝ) (1 / 4)) :
    phase (combined (leptons hu hw) α) v =
      sin (arctan (ratio (u^2) (w^2) v / π)) := by
  have e := positive hu hw hα hv
  have p : 0 < (face (combined (leptons hu hw) α) v 1).im := by
    rw [face_im]
    exact mul_pos pi_pos e
  rw [phase,cos_at_ratio _ p,face_re,face_im,div_mul_eq_div_div_swap,
    sum_real hu hw α ⟨hv.1.le,by linarith [hv.2]⟩,sum_density,
    mul_div_mul_left _ _ (by positivity : α/(3*π) ≠ 0),ratio]

private theorem level_le (hn : n ≤ 4) {c : ℝ} (hc : c ∈ levels n) : c ≤ 0.81 := by
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hc
  have a : (k:ℝ) < n := by exact_mod_cast Finset.mem_range.mp hk
  have b : (n:ℝ) ≤ 4 := by exact_mod_cast hn
  have l : π/5 ≤ (k+1)*π/(n+1) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pi_pos, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) pi_pos.le]
  have r : (k+1)*π/(n+1) ≤ π := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pi_pos]
  refine (strictAntiOn_cos.antitoneOn ⟨by positivity,by linarith [pi_pos]⟩
    ⟨by positivity,r⟩ l).trans ?_
  rw [cos_pi_div_five]
  have q : √(5:ℝ) ≤ 2.24 := (sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  linarith

private theorem sin_comp : Monotone (fun t => sin (arctan t)) :=
  fun _ _ le => strictMonoOn_sin.monotoneOn (Ioo_subset_Icc_self (arctan_mem_Ioo _))
    (Ioo_subset_Icc_self (arctan_mem_Ioo _)) (arctan_mono le)

/-- The sign alignment construction needs order only across the
levels of the second Chebyshev polynomial, a weaker hypothesis than
monotonicity of the phase on the entire cut. -/
theorem ordered (hα : 0 < α) (hn : n ≤ 4) :
    ∀ c ∈ levels n, ∀ t ∈ Ioo (0 : ℝ) (1 / 4), ∀ r ∈ Ioo (0 : ℝ) (1 / 4),
      t < r → c ≤ phase (combined (leptons hu hw) α) r →
        c ≤ phase (combined (leptons hu hw) α) t := by
  intro c hc t ht r hr h e
  obtain ⟨a,b⟩ := mass_box hu hw
  rw [phase_ratio hu hw hα hr] at e
  rw [phase_ratio hu hw hα ht]
  by_cases l : t ≤ 0.00125
  · have z := early a b ht.1 l
    have j : 1.39 ≤ ratio (u^2) (w^2) t / π := by
      rw [le_div_iff₀ pi_pos]
      linarith only [z,pi_lt_d4]
    refine (level_le hn hc).trans (le_trans ?_ (sin_comp j))
    simp only [sin_arctan]
    rw [le_div_iff₀ (by positivity)]
    have q : √(1+(1.39:ℝ)^2) ≤ 1.715 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    linarith
  exact e.trans (sin_comp (div_le_div_of_nonneg_right
    (late a b ⟨le_of_not_ge l,ht.2⟩ ⟨(le_of_not_ge l).trans h.le,hr.2⟩ h.le) pi_pos.le))

end Mixed

end Zitter.BubbleChain
