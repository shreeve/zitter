/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSnBallWeight
import Zitter.BoundSnFactor

/-!
# The tin magnetic correction for filled spheres
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {z r R B : ℝ} {a : Orbital}

theorem Fits.sn_ball_cost (f : Fits 1 z (shells (filled z R)) a)
    (hz : z ∈ Icc 0.3648676 0.3648677) (p : 0 < R) (q : R ≤ 0.016)
    (hr : 0 < r) (n : r ≠ R) :
    ∃ y, HasDerivAt (fun s => z ^ 2 * (snBallWeight R s * density a.P a.Q s)) y r ∧
      y + 0.3 * z ^ 2 * filledOverlap R a.P a.Q r ≤
        missing z (shells (filled z R)) r *
          (2 * swing z a.P a.Q r + (2 * root z - 1) * flow a.P a.Q r) := by
  rcases n.lt_or_gt with h|h
  · obtain ⟨b, i⟩ := sn_ball_step p hr h
    have j := f.sn_ball_current hz p q (fun _ t l => filled_inside f.charge.le t l) hr h.le
    obtain ⟨x, d, k⟩ := f.weighted_current hr b i j
    refine ⟨_, d, le_trans (le_of_eq ?_) k⟩
    rw [filledOverlap, min_eq_left h.le]
    ring
  have u : missing z (shells (filled z R)) r = 0 := by
    rw [missing, effective, filled_outside f.charge.le p h.le, point]
    field_simp
    ring
  refine ⟨0, (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [lt_mem_nhds h] with s hs
    rw [sn_ball_zero p hs.le, zero_mul, mul_zero]
  simp [u, filledOverlap, min_eq_right h.le, div_self p.ne']

theorem sn_ball_factor (hz : z ∈ Icc 0.3648676 0.3648677) (hB : B ≠ 0)
    (hr : snA ≤ R) (q : R ≤ 0.016)
    (e : (orbital (filled z R) 1).E - root z ≤ 0.00000386) :
    magneticG (filled z R) B 1 - diracG z ≤
      3.8071 * ((orbital (filled z R) 1).E - root z) := by
  have p := snA_pos.trans_le hr
  have z₀ : 0 < z := by linarith only [hz.1]
  have z₁ : z < 1 := by linarith only [hz.2]
  have f := filled_fit one_pos z₀ z₁ p
  have b := f.radial.beta_lt_one f.regular f.localized f.pos
  have v := f.radial.charge_virial f.regular f.localized f.mass f.bounds f.concave
  rw [div_one] at v
  have m := filled_virial one_pos z₀ z₁ p
  dsimp only at m
  rw [one_mul] at m
  have w := f.sn_average p (sn_ball_cont R) (fun _ h => sn_ball_zero p h)
    (filled_overlap_int one_pos z₀ z₁ p) m (c := 0.3) (fun _ i j => f.sn_ball_cost hz p q i j)
  have j : 0.00169 ≤ 0.3 * z * R := by
    unfold snA at hr
    linarith only [mul_le_mul hz.1 hr (by norm_num) z₀.le]
  have g := f.radial.inferred_mean f.regular f.localized one_pos hB
  rw [inferred] at g
  have l := f.floor
  rw [one_mul] at l
  have u := sn_conversion hz j b.le l e (a := w) (by linarith only [v])
  rw [magneticG, diracG]
  linarith only [g, u]

end Zitter.BoundElectron
