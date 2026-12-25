/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTinExterior

/-!
# Lower bound for the maximum possible shift at the tin radius
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {z : ℝ} {a : Orbital} {V : ℝ → ℝ}

theorem Fits.tin_outer_ceiling (f : Fits 1 z V a)
    (hz : z ∈ Icc 0.3648676 0.3648677) (e : a.E - root z ≤ 0.00000379)
    (v : ∀ r, tinR ≤ r → V r = point z r) :
    tinCorrected z a tinR ≤ 0.000016524 := by
  obtain ⟨l, j, _⟩ := tin_window hz
  have i := ground_sq_int f.mass f.charge f.subcritical
  have g : IntegrableOn (fun r => 0.0000037916 * ground 1 z r ^ 2) (Ioi 0) :=
    i.1.integrable.const_mul 0.0000037916
  have u : tinR ≤ 5 := by norm_num [tinR]
  have t : tinCorrected z a tinR ≤ ∫ r in Ioi tinR, 0.0000037916 * ground 1 z r ^ 2 := by
    refine joined_bound (G := tinTrace z a) u (g.mono_set (Ioi_subset_Ioi tinR_pos.le))
      (fun r h => f.tin_close hz e (tinR_pos.trans_le h.1) h.2 (v r h.1))
      (fun r h => f.tin_far hz e h (v r (u.trans h))) ?_ ?_
    · have b := f.tin_trace (by norm_num : (0 : ℝ) < 5)
      exact div_le_self b (le_add_of_nonneg_right
        (mul_nonneg (tin_aux_pos l j (by norm_num) le_rfl) b))
    · exact riccati_endpoint (ground_regular f.mass f.charge f.subcritical).rightP
        (eventually_gt_atTop 0) (fun r hr => frame_sign f.charge (f.pos _ hr)
          (f.lower _ hr).1 (f.lower _ hr).2)
  refine (t.trans (setIntegral_mono_set g (ae_of_all _ fun _ => by dsimp; positivity)
    (Filter.Eventually.of_forall (Ioi_subset_Ioi tinR_pos.le)))).trans ?_
  rw [integral_const_mul, i.2]
  linarith only [tin_mass l j hz.1]

theorem Fits.tin_inner_floor (f : Fits 1 z V a)
    (hz : z ∈ Icc 0.3648676 0.3648677) (e : a.E - root z ≤ 0.00000379)
    (v : ∀ r, 0 < r → r ≤ tinR → V r = -(z * tinR⁻¹)) :
    0.000016524 < tinCorrected z a tinR := by
  obtain ⟨l, j, _⟩ := tin_window hz
  have b := f.tin_boundary hz e v
  have i : 0.000264 ≤ tinR ^ (2 * root z) := tin_radius_power l j
  have y : 0.99125 ≤ exp (-(2 * (1 * z) * tinR)) := by
    refine le_trans ?_ (add_one_le_exp _)
    unfold tinR
    linarith only [hz.2]
  have t : 0.00001699 ≤ tinTrace z a tinR := by
    rw [tinTrace, ground_sq _ _ tinR_pos]
    exact le_trans (by norm_num)
      (mul_le_mul (mul_le_mul i y (by norm_num) (by unfold tinR; positivity)) b
        (by norm_num) (by unfold tinR; positivity))
  have d : tinAux (2 * root z) tinR ≤ 1653 := by
    rw [tinAux, ← le_sub_iff_add_le', div_le_iff₀
      (rpow_pos_of_pos tinR_pos (2 * root z))]
    unfold tinR at i ⊢
    linarith only [i]
  have n := tin_aux_pos l j tinR_pos (by norm_num [tinR])
  have k := f.tin_trace tinR_pos
  rw [tinCorrected, lt_div_iff₀ (by positivity)]
  linarith only [t, mul_le_mul_of_nonneg_right d k]

/-- Upper and lower solutions cannot match at or below the quoted upper
shift. This is a theorem about an idealized shell for testing attainability. -/
theorem tin_shell (hz : z ∈ Icc 0.3648676 0.3648677) :
    root z + 0.000003790 < shellEnergy 1 z tinR := by
  have h : 0 < z := by linarith only [hz.1]
  have u : z < 1 := by linarith only [hz.2]
  have f := shell_fit one_pos h u tinR
  by_contra! t
  unfold shellEnergy at t
  have e : (orbital (singleShell z tinR.toNNReal) 1).E - root z ≤ 0.00000379 := by
    linarith only [t]
  have a := f.tin_outer_ceiling hz e (fun r hr => by
    rw [simple_potential h tinR_pos.le, max_eq_left hr, point, neg_div, div_eq_mul_inv])
  exact (f.tin_inner_floor hz e (fun r _ hr => by
    rw [simple_potential h tinR_pos.le, max_eq_right hr])).not_ge a

end Zitter.BoundElectron
