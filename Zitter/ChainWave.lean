/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainInactive

/-!
# Uniform estimates above and below a pair threshold

The estimates are intentionally one-sided. We need to locate the
spectral phase relative to a small number of levels, not estimate
the entire amplitude with high relative precision.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Cut


variable {d u v s z t : ℝ}

theorem speed_le_pair (hd : 0 < d) (hv : 0 ≤ v) : speed d v ≤ pair d v := by
  obtain ⟨p,q⟩ := speed_range hd hv
  unfold pair
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ p q (n := 2)) p]

theorem pair_le_one (hd : 0 < d) (hv : 0 ≤ v) : pair d v ≤ 1 := by
  obtain ⟨p,q⟩ := speed_range hd hv
  unfold pair
  nlinarith [mul_nonneg (sq_nonneg (1-speed d v)) (by linarith : 0 ≤ 2+speed d v)]

theorem wave_mono (hs : 0 ≤ s) (hz : z < 1) (e : s ≤ z) : wave s ≤ wave z := by
  have a := sub_pos.mpr hz
  have b := sub_pos.mpr (e.trans_lt hz)
  exact Real.log_le_log (by positivity : 0 < (1+s)/(1-s))
    (div_le_div₀ (by linarith) (by linarith) a (by linarith))

theorem wave_ge (hs : 0 ≤ s) (hz : s < 1) : 2*s ≤ wave s := by
  let F (u : ℝ) := log (1+u) - log (1-u) - 2*u
  have a (u : ℝ) (hu : u ∈ Icc (0:ℝ) s) :
      HasDerivAt F (1/(1+u)+1/(1-u)-2) u := by
    have p : 0 < 1+u := by linarith [hu.1]
    have q : 0 < 1-u := by linarith [hu.2]
    refine (((((hasDerivAt_id' u).const_add 1).log p.ne').sub
      (((hasDerivAt_id' u).const_sub 1).log q.ne')).sub
        ((hasDerivAt_id' u).const_mul 2)).congr_deriv ?_
    ring
  have m : MonotoneOn F (Icc 0 s) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun u => 1/(1+u)+1/(1-u)-2) (convex_Icc _ _)
      (fun u hu => (a u hu).continuousAt.continuousWithinAt)
    · exact fun u hu => (a u (interior_subset hu)).hasDerivWithinAt
    intro u hu
    rw [interior_Icc] at hu
    have p : 0 < 1+u := by linarith [hu.1]
    have q : 0 < 1-u := by linarith [hu.2]
    field_simp
    nlinarith [sq_nonneg u]
  have l := m ⟨le_rfl,hs⟩ ⟨hs,le_rfl⟩ hs
  rw [wave,log_div (by positivity) (sub_pos.mpr hz).ne']
  simp [F] at l
  linarith

private theorem floor_aux (hs : 0 ≤ s) (hz : s ≤ 1) :
    -5.37 ≤ s^2-8/3 + (s*(3-s^2)/2)*(2*s-4.9) := by
  have u : 0 ≤ s^3 - 3*0.67^2*s + 2*0.67^3 := by
    nlinarith [mul_nonneg (sq_nonneg (s-0.67)) (by linarith : 0 ≤ s+1.34)]
  nlinarith [mul_nonneg (pow_nonneg hs 3) (sub_nonneg.mpr hz),sq_nonneg (s-0.675)]

/-- Uniform one-species floor for H - 4.9 f. -/
theorem phase_floor (hd : d ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    -5.37 ≤ hilbert (pair d) v - 4.9 * pair d v := by
  by_cases m : v < d / 4
  · have b := speed_lt_one hd.1 hv.1
    have a := (speed_pos hd.1 m).le
    rw [active hd ⟨hv.1,m⟩]
    have p := mul_le_mul_of_nonneg_left (wave_ge a b) (pair_nonneg hd.1 hv.1.le)
    unfold pair at p ⊢
    linarith [floor_aux a b.le]
  rw [(pair_ends hd.1).2 _ (le_of_not_gt m)]
  linarith [inactive_floor hd hv (le_of_not_gt m)]

theorem large_real (hd : d ∈ Ioc (0 : ℝ) 1) (hv : 0 < v) (hs : 0 < s) (hs' : s < 1)
    (e : 4 * v ≤ (1 - s ^ 2) * d) {N : ℝ} (hn : 0 < N)
    (l : N * (1 - s) ≤ 1 + s) (b : 0 ≤ t) (w : t ≤ log N) :
    s^2-8/3 + s*t ≤ hilbert (pair d) v := by
  have h := hd.1
  have a : v < d / 4 := by
    nlinarith [mul_pos (sq_pos_of_pos hs) h]
  have z : s ≤ speed d v := by
    rw [speed,Real.le_sqrt hs.le]
    · field_simp
      nlinarith
    · rw [sub_nonneg]
      field_simp
      linarith
  have m := mul_le_mul z (w.trans ((log_le_log hn ((le_div_iff₀ (sub_pos.mpr hs')).mpr l)).trans
    (wave_mono hs.le (speed_lt_one h hv) z))) b (hs.le.trans z)
  rw [active hd ⟨hv,a⟩]
  have p := speed_le_pair h hv.le
  have q := wave_ge (hs.le.trans z) (speed_lt_one h hv)
  nlinarith [mul_le_mul_of_nonneg_right p (by linarith : 0 ≤ wave (speed d v))]

end Cut

end Zitter.BubbleChain
