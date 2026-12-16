/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ElectronDiagram
import Zitter.LeptonNumbers

/-!
# Size of the virtual-muon and virtual-tau terms

The inverse coupling interval is the 2020 rubidium recoil input. The mass
ratios are the 2022 CODATA inputs. The predictions use no experimental
electron anomaly. The final size comparison separately uses the quoted
2023 uncertainty 0.13 × 10⁻¹² on g/2.
-/

noncomputable section
namespace Zitter.ElectronLoop
open Vertex Real Set Filter Topology

variable {m M R : ℝ}

private theorem factor_range (hr : R ∈ Icc 137.035999195 137.035999217) :
    10 ^ 12 * ((1/R)/π)^2 ∈ Icc (5395490.2600 : ℝ) 5395490.2620 := by
  have p : 0 < R := by linarith [hr.1]
  have lo := mul_le_mul hr.1 pi_gt_d20.le (by norm_num) p.le
  have hi := mul_le_mul hr.2 pi_lt_d20.le pi_pos.le (by norm_num)
  rw [div_div, div_pow, one_pow, ← mul_div_assoc, mul_one]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (mul_pos p pi_pos).le hi 2]
  · rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by norm_num) lo 2]

/-- Electron anomalous moment shift from one muon loop only. This is
a limit of the matrix-and-cut expression with a nonzero transfer. -/
theorem muon_prediction (hm : 0 < m) (hM : 0 < M)
    (h : m / M ∈ Icc (0.00483633159 : ℝ) 0.00483633181)
    (hr : R ∈ Icc (137.035999195 : ℝ) 137.035999217) :
    ∃ a : ℝ, 10 ^ 12 * a ∈ Icc 2.80424483 2.80424511 ∧
      ∀ v : ℝ, Tendsto (fun b : ℝ => leptonDiagram γhatUp m M (1/R)
        (breit m (-b)) (breit m b)) (𝓝[>] 0) (𝓝 v) ↔ v = a := by
  have r : 0 < R := by linarith [hr.1]
  refine ⟨_,?_,fun v => lepton_iff hm hM (show 0 ≤ 1/R by positivity) v⟩
  obtain ⟨l,u⟩ := (muon_coefficient h).1
  obtain ⟨p,q⟩ := factor_range hr
  rw [← mul_assoc]
  exact ⟨by linarith only [mul_le_mul p l (by norm_num) (by positivity)],
    by linarith only [mul_le_mul q u (by linarith only [l]) (by norm_num)]⟩

/-- The corresponding tau-loop shift in the same units. -/
theorem tau_prediction (hm : 0 < m) (hM : 0 < M)
    (h : m / M ∈ Icc (0.000287566 : ℝ) 0.000287604)
    (hr : R ∈ Icc (137.035999195 : ℝ) 137.035999217) :
    ∃ a : ℝ, 10 ^ 12 * a ∈ Icc 0.0099149 0.0099177 ∧
      ∀ v : ℝ, Tendsto (fun b : ℝ => leptonDiagram γhatUp m M (1/R)
        (breit m (-b)) (breit m b)) (𝓝[>] 0) (𝓝 v) ↔ v = a := by
  have r : 0 < R := by linarith [hr.1]
  refine ⟨_,?_,fun v => lepton_iff hm hM (show 0 ≤ 1/R by positivity) v⟩
  obtain ⟨l,u⟩ := tau_coefficient h
  obtain ⟨p,q⟩ := factor_range hr
  rw [← mul_assoc]
  exact ⟨by linarith only [mul_le_mul p l (by norm_num) (by positivity)],
    by linarith only [mul_le_mul q u (by linarith only [l]) (by norm_num)]⟩

/-- Size in units of the 2023 experimental uncertainty. This is a scale
comparison. The experiment measures the sum of contributions. -/
theorem muon_scale {a : ℝ} (h : 10 ^ 12 * a ∈ Icc 2.80424483 2.80424511) :
    21.57 * 0.00000000000013 < a ∧ a < 21.58 * 0.00000000000013 :=
  ⟨by linarith [h.1], by linarith [h.2]⟩

end Zitter.ElectronLoop
