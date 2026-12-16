/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.GapEnvelope

/-!
# Comparing the nonlinear tail with a shifted sine

Take Z = exp(t/2) D. Pair (Z, Z') with a solution of the homogeneous
oscillator equation. An integrated majorant on the nonlinear remainder
leaves a strictly positive Wronskian at the upper endpoint.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {a T k : ℝ} {D N : ℝ → ℝ}

/-- A fixed shift of 1/2 in log squared momentum makes the
oscillator boundary test strictly positive. -/
theorem gap_oscillator (hk : k ∈ Ioc 0 (1 / 10)) (ha : a = 1 / 4 + k ^ 2) (ht : 0 ≤ T)
    (cd : ContinuousOn D (Icc 0 T)) (cn : ContinuousOn N (Icc 0 T))
    (h0 : D 0 = 1)
    (hp : ∀ t ∈ Icc 0 T, D t ∈ Ioc 0 1 ∧ N t ≤ 0)
    (dd : ∀ t ∈ Ioo 0 T, HasDerivAt D (N t) t)
    (dn : ∀ t ∈ Ioo 0 T, HasDerivAt N (-N t - a * exp t * D t / (exp t + D t ^ 2)) t)
    (hu : N T = -D T) :
    0 < cos (k * (T + 1 / 2)) + sin (k * (T + 1 / 2)) / (2 * k) := by
  let z (t : ℝ) := k * (t + 1 / 2)
  let W (t : ℝ) := exp (t / 2) * (D t * cos (z t) - (N t + D t / 2) * (sin (z t) / k))
  let R (t : ℝ) := (39 / 100) * exp (-7 * t / 8) * (8 / 7 * (t + 1 / 2) + 64 / 49)
  let U (t : ℝ) := exp (t / 2) * a * D t ^ 3 / (exp t + D t ^ 2)
  let F (t : ℝ) := -U t * (sin (z t) / k) + (39 / 100) * exp (-7 * t / 8) * (t + 1 / 2)
  have hk' := hk.1
  have ha' : a ∈ Icc (1 / 4) (13 / 50) := by constructor <;> nlinarith [hk.2]
  have ha0 : 0 < a := by linarith [ha'.1]
  have hm : MonotoneOn (fun t => W t - R t) (Icc 0 T) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := F) (convex_Icc _ _)
    · have cz : Continuous z := by unfold z; fun_prop
      unfold W R
      fun_prop
    · rw [interior_Icc]
      intro t hh
      have hi := hasDerivAt_id' t
      have dz : HasDerivAt z k t := by
        simpa only [mul_one] using ((hi.add_const (1 / 2)).const_mul k)
      have dx := dd t hh
      have dy := dn t hh
      have dw : HasDerivAt W (-U t * (sin (z t) / k)) t := by
        have hA := dx.fun_mul dz.cos
        have hB := (dy.add (dx.div_const 2)).fun_mul (dz.sin.div_const k)
        refine (((hi.div_const 2).exp).fun_mul (hA.sub hB)).congr_deriv ?_
        dsimp [U]
        have hpos : 0 < exp t + D t ^ 2 := by positivity
        rw [ha]
        field_simp
        ring
      have dr : HasDerivAt R (-(39 / 100) * exp (-7 * t / 8) * (t + 1 / 2)) t := by
        have dh := (((hi.const_mul (-7)).div_const 8).exp).const_mul (39 / 100)
        have dh' := ((hi.add_const (1 / 2)).const_mul (8 / 7)).add_const (64 / 49)
        refine (dh.fun_mul dh').congr_deriv ?_
        ring
      apply HasDerivAt.hasDerivWithinAt
      refine (dw.sub dr).congr_deriv ?_
      unfold F
      ring
    · rw [interior_Icc]
      intro t hh
      have h1 := Ioo_subset_Icc_self hh
      have ht' := hh.1
      have hd' := (hp t h1).1.1
      have hub : U t ≤ (39 / 100) * exp (-7 * t / 8) :=
        gap_remainder ha' hd' (gap_envelope ha'.1 cd cn h0 hp dd dn t h1)
      have hU : 0 ≤ U t := by unfold U; positivity
      have hz : sin (z t) / k ≤ t + 1 / 2 := by
        rw [div_le_iff₀ hk', mul_comm]
        exact sin_le (by unfold z; positivity)
      unfold F
      rw [neg_mul, neg_add_eq_sub, sub_nonneg]
      exact (mul_le_mul_of_nonneg_left hz hU).trans
        (mul_le_mul_of_nonneg_right hub (by positivity))
  have start : 0 < W 0 - R 0 := by
    have e : (N 0 + 1 / 2) * (sin (k / 2) / k) ≤ 1 / 4 := by
      have hs := sin_nonneg_of_nonneg_of_le_pi (by positivity : 0 ≤ k / 2)
        (by linarith [hk.2, pi_gt_d2])
      have hf : sin (k / 2) / k ≤ 1 / 2 := by
        rw [div_le_iff₀ hk']
        linarith [sin_le (by positivity : 0 ≤ k / 2)]
      have hv := mul_nonpos_of_nonpos_of_nonneg (hp 0 ⟨le_rfl, ht⟩).2 (div_nonneg hs hk'.le)
      linarith
    have hcos : 99 / 100 ≤ cos (k / 2) := by
      nlinarith [hk.2, one_sub_sq_div_two_le_cos (x := k / 2)]
    have hz : z 0 = k / 2 := by unfold z; ring
    unfold W R
    rw [h0, hz, zero_div, exp_zero, mul_zero, zero_div, exp_zero]
    linarith
  have hT := lt_of_lt_of_le start (hm ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)
  have hr : 0 ≤ R T := by unfold R; positivity
  have he : W T = exp (T / 2) * D T * (cos (z T) + sin (z T) / (2 * k)) := by
    unfold W
    rw [hu]
    ring
  change 0 < W T - R T at hT
  rw [he] at hT
  exact pos_of_mul_pos_right (lt_of_le_of_lt hr (sub_pos.mp hT))
    (mul_pos (exp_pos _) (hp T ⟨ht, le_rfl⟩).1.1).le

end Zitter.MassScale
