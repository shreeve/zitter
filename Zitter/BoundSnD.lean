/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSnDParameters
import Zitter.BoundDTrial

/-!
# A shape-independent check on the 3d splitting in tin
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k m z E e u v g b c s t r : ℝ} {V P Q A D : ℝ → ℝ}

variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

/-- Static Coulomb field in reduced Compton units. A bound on the sixth
charge moment suffices. Only the lower 3d state needs a nodeless upper
component. We take the separated Dirac equations as physical input. -/
theorem sn_d_abstract {T ε : ℝ} (hz : μ.real univ ∈ Icc 0.3648676 0.3648677)
    (x : IntegrableOn (dEnvelope (μ.real univ) (shells μ)) (Ioi 0))
    (t : (∫ r in Ioi (0 : ℝ), dEnvelope (μ.real univ) (shells μ) r) ≤ T)
    (nε : 0 ≤ ε) (yε : T ≤ 11260000 * ε)
    (h : Channel 2 1 E (shells μ) P Q) (a : Regular P Q)
    (p : ∀ x, 0 < x → 0 < P x) : E ≤ 0.99252044 + ε := by
  obtain ⟨_, g, u, hg, hu, ag, au, w, l, hv, hs, hb, hc⟩ := sn_d_parameters hz
  have k : 0 < μ.real univ := by linarith only [hz.1]
  have y : 0 < (g + 1) / u := by positivity
  rcases le_or_gt ((g + 1) / u) E with q|q
  · obtain ⟨f, m, _, b⟩ := d_point k hg hu ag au
    have n : μ.real univ / (1 + (g + 1) / u) ≤ 0.184 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hz.2, l.1]
    have r := h.d_trial a p f m b y q (spherical_source μ).1
      (fun r hr => (shells_above_point μ r hr).1) d_weight.1 x
      (fun _ hr => d_weight_le ⟨w.1, by linarith only [w.2]⟩ hv.2 hb.1 hr)
      (fun _ hr => d_envelope_bound w hv.1 hb hc hs n (by positivity)
        hr (shells_above_point μ _ hr).1)
    have s := (mul_le_mul_of_nonneg_left d_weight.2 (sub_nonneg.mpr q)).trans (r.trans t)
    linarith only [s, l.2, yε]
  linarith only [q, l.2, nε]

theorem sn_d_upper (hz : μ.real univ ∈ Icc 0.3648676 0.3648677)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 6) μ)
    (j : (∫ R : ℝ≥0, (R : ℝ) ^ 6 ∂μ) ≤ μ.real univ * 2.9 ^ 6)
    (h : Channel 2 1 E (shells μ) P Q) (a : Regular P Q)
    (p : ∀ x, 0 < x → 0 < P x) : E ≤ 0.99252044 + 0.00000078 := by
  obtain ⟨x, y⟩ := d_envelope_area μ hz i j
  exact sn_d_abstract hz x y (by norm_num) (by norm_num) h a p

/-- In particular this applies to the muon, with M in keV and lengths in
its reduced Compton units. No magnetism, recoil or radiation is included. -/
theorem tin_d_splitting {M : ℝ} (mass : 105658 ≤ M)
    (hz : μ.real univ ∈ Icc 0.3648676 0.3648677)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 6) μ)
    (j : (∫ R : ℝ≥0, (R : ℝ) ^ 6 ∂μ) ≤ μ.real univ * 2.9 ^ 6)
    (h : Channel 2 1 E (shells μ) P Q) (a : Regular P Q)
    (p : ∀ x, 0 < x → 0 < P x)
    (f : Channel (-3) 1 e (shells μ) A D) (b : Regular A D) (w : -1 < e) :
    5.832 < M * (e - E) := by
  have k := sn_d_upper hz i j h a p
  have v := (sn_d_parameters hz).1
  have z := f.circular_floor b w (show 0 < μ.real univ / 3 by linarith only [hz.1])
    (by linarith only [hz.2]) (fun r hr => by
      rw [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
      exact shells_above_point μ r hr)
  have t : 0.0000552 ≤ e - E := by linarith only [v,z,k]
  exact lt_of_lt_of_le (by norm_num : (5.832 : ℝ) < 105658 * 0.0000552)
    (mul_le_mul mass t (by norm_num) (by linarith only [mass]))

end Zitter.BoundElectron
