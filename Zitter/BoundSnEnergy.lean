/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSnAllowance

/-!
# A comparison energy near the muonic tin radius
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {z : ℝ}

theorem sn_outer_mass (hz : z ∈ Icc 0.3648676 0.3648677) {R : ℝ}
    (a : 0 < R) (w : R * R ^ (2 * root z) ≤ 0.000007) :
    4.355763 ≤ ∫ r in Ioi R, ground 1 z r ^ 2 := by
  obtain ⟨l,j,_⟩ := tin_window hz
  have h : 0 < z := by linarith only [hz.1]
  have u : z < 1 := by linarith only [hz.2]
  have i := ground_sq_int one_pos h u
  have t : IntegrableOn (fun _ => R ^ (2 * root z)) (Ioc (0 : ℝ) R) :=
    integrableOn_const (by simp)
  have b := setIntegral_mono_on (i.1.mono_set Ioc_subset_Ioi_self) t measurableSet_Ioc
    (fun r hr => by
      have p : 0 < r := hr.1
      rw [ground_sq _ _ p]
      exact (mul_le_of_le_one_right (rpow_nonneg p.le _)
        (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans
          (rpow_le_rpow p.le hr.2 (by linarith only [l])))
  rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left a.le, smul_eq_mul] at b
  have e := i.2
  rw [← Ioc_union_Ioi_eq_Ioi a.le,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (i.1.mono_set Ioc_subset_Ioi_self) (i.1.mono_set (Ioi_subset_Ioi a.le))] at e
  linarith only [b, e, w, tin_mass_floor l j h hz.2]

theorem Fits.sn_exterior {V : ℝ → ℝ} {a : Orbital} (f : Fits 1 z V a)
    (hz : z ∈ Icc 0.3648676 0.3648677)
    {R : ℝ} (l : 0 < R) (h : R ≤ 1) (w : R * R ^ (2 * root z) ≤ 0.000007)
    (t : tinTrace z a R ≤ 0.00001706015)
    (v : ∀ r, R ≤ r → V r = point z r) :
    (a.E - root z) * 4.35572853 ≤
      tinTrace z a R / (1 + snAux (2 * root z) R * tinTrace z a R) := by
  have n := sub_nonneg.mpr (by simpa only [one_mul] using f.floor : root z ≤ a.E)
  linarith only [f.sn_allowance hz l h t v,
    mul_le_mul_of_nonneg_left (sn_outer_mass hz l w) n]

/-- Static 1s energy of the ideal comparison shell. The numerical inputs
are the interval of couplings and a radius in Compton units. -/
theorem sn_energy_cap (hz : z ∈ Icc 0.3648676 0.3648677) :
    shellEnergy 1 z snR - root z ≤ 0.0000038125 := by
  have h : 0 < z := by linarith only [hz.1]
  have u : z < 1 := by linarith only [hz.2]
  have f := shell_fit one_pos h u snR
  have t := f.sn_trace_bound hz (fun r _ hr => by
    rw [simple_potential h snR_pos.le, max_eq_right hr])
  have w : snR * snR ^ (2 * root z) ≤ 0.000007 :=
    (mul_le_mul_of_nonneg_left (sn_power (tin_window hz).1) snR_pos.le).trans (by norm_num [snR])
  have v := f.sn_exterior hz snR_pos (by norm_num [snR]) w t (fun r hr => by
    rw [simple_potential h snR_pos.le, max_eq_left hr, point, neg_div, div_eq_mul_inv])
  have b := sn_aux_start (tin_window hz).1
  have n := f.tin_trace snR_pos
  have k := (sn_aux_bound f.charge snR_pos (by norm_num [snR])).1
  let a := orbital (singleShell z snR.toNNReal) 1
  have c : tinTrace z a snR / (1 + snAux (2 * root z) snR * tinTrace z a snR) ≤
      0.00001660611 := by
    unfold a
    rw [div_le_iff₀ (by positivity)]
    linarith only [t, mul_le_mul_of_nonneg_right b n]
  unfold shellEnergy
  linarith only [v, c]

end Zitter.BoundElectron
