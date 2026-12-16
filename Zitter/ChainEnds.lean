/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainBelow

/-!
# The phase crosses the whole range

For the three charged leptons the normalized boundary value is
continuous even through the inner thresholds. The real part diverges
positively at inverse mass zero. At the other end all densities vanish
and the real part is strictly negative. These facts force the phase
cosine to traverse all Chebyshev levels.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Mixed
open Cut


variable {u w v x α : ℝ} {n : ℕ}
variable (hu : u ∈ Icc (0.00483633159 : ℝ) 0.00483633181)
  (hw : w ∈ Icc (0.000287566 : ℝ) 0.000287604)

variable {d e : ℝ}

/-- Coordinates for comparing the phase cosine with fixed levels. -/
def project (r : ℝ) := sin (arctan (r/π))

theorem project_mono : StrictMono project := by
  intro r s h
  exact strictMonoOn_sin (Ioo_subset_Icc_self (arctan_mem_Ioo _))
    (Ioo_subset_Icc_self (arctan_mem_Ioo _)) (arctan_strictMono (div_lt_div_of_pos_right h pi_pos))

theorem density_cont (d e : ℝ) : Continuous (density d e) :=
  ((continuous_pair 1).add (continuous_pair d)).add (continuous_pair e)

variable (hd : d ∈ Icc (0.00002339 : ℝ) 0.000023391) (he : e ∈ Ioc (0 : ℝ) 0.000000084)

include hd he in
theorem total_cont : ContinuousOn (total d e) (Ioo (0 : ℝ) 1) :=
  ((hilbert_cont one_pos).add (hilbert_cont (mu_range hd).1)).add (hilbert_cont he.1)

include hd he in
theorem ratio_cont : ContinuousOn (ratio d e) (Ioo (0 : ℝ) (1 / 4)) :=
  ((total_cont hd he).mono (Ioo_subset_Ioo le_rfl (by norm_num))).div
    (density_cont _ _).continuousOn (fun _ hv => (density_pos hd he hv).ne')

include hd he in
theorem ratio_top : Tendsto (ratio d e) (𝓝[>] 0) atTop := by
  have p := ((real_top one_range).atTop_add_atTop (real_top (mu_range hd))).atTop_add_atTop
    (real_top (tau_range he))
  have a : density d e 0 = 3 := by
    rw [density,(pair_ends one_pos).1,(pair_ends (mu_range hd).1).1,(pair_ends he.1).1]
    norm_num
  have q : Tendsto (density d e) (𝓝[>] 0) (𝓝 3) := by
    rw [← a]
    exact (density_cont _ _).continuousAt.continuousWithinAt
  unfold ratio
  simp only [div_eq_mul_inv]
  exact p.atTop_mul_pos
    (show (0:ℝ) < 3⁻¹ by norm_num) (q.inv₀ (by norm_num))

include hd he in
theorem ratio_bottom : Tendsto (ratio d e) (𝓝[<] (1 / 4)) atBot := by
  have h : 1 / 4 ∈ Ioo (0 : ℝ) 1 := by norm_num
  have b : d/4 ≤ 1 / 4 := by linarith [hd.2]
  have c : e/4 ≤ 1 / 4 := by linarith [he.2]
  have m : total d e (1 / 4) < 0 := by
    rw [total]
    linarith [inactive_upper one_range h le_rfl,inactive_nonpos (mu_range hd) h b,
      inactive_nonpos (tau_range he) h c]
  have z : density d e (1 / 4) = 0 := by
    rw [density,(pair_ends one_pos).2 _ le_rfl,(pair_ends (mu_range hd).1).2 _ b,
      (pair_ends he.1).2 _ c]
    norm_num
  have j : Tendsto (density d e) (𝓝[<] (1 / 4)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · rw [← z]
      exact (density_cont _ _).continuousAt.continuousWithinAt
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 / 4 by norm_num)] with r hr
    exact density_pos hd he hr
  have p := (total_cont hd he).continuousAt (Ioo_mem_nhds h.1 h.2)
  unfold ratio
  simp only [div_eq_mul_inv]
  exact
    (p.tendsto.mono_left nhdsWithin_le_nhds).neg_mul_atTop m (tendsto_inv_nhdsGT_zero.comp j)

theorem phase_cont (hα : 0 < α) :
    ContinuousOn (phase (combined (leptons hu hw) α)) (Ioo (0 : ℝ) (1 / 4)) := by
  obtain ⟨a,b⟩ := mass_box hu hw
  exact (continuous_sin.comp_continuousOn (continuous_arctan.comp_continuousOn
    ((ratio_cont a b).div_const π))).congr (fun _ => phase_ratio hu hw hα)

theorem phase_ends (hα : 0 < α) :
    Tendsto (phase (combined (leptons hu hw) α)) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (phase (combined (leptons hu hw) α)) (𝓝[<] (1 / 4)) (𝓝 (-1)) := by
  obtain ⟨a,b⟩ := mass_box hu hw
  have h : (0:ℝ) < 1 / 4 := by norm_num
  constructor
  · have p := (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      ((ratio_top a b).atTop_div_const pi_pos)
    rw [← sin_pi_div_two]
    refine (continuous_sin.continuousAt.tendsto.comp p).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT h] with x hx
    exact (phase_ratio hu hw hα hx).symm
  have p := (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    ((ratio_bottom a b).atBot_div_const pi_pos)
  rw [show (-1:ℝ) = sin (-(π/2)) by simp]
  refine (continuous_sin.continuousAt.tendsto.comp p).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT h] with x hx
  exact (phase_ratio hu hw hα hx).symm

end Mixed

end Zitter.BubbleChain
