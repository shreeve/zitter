/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTinShell

/-!
# Attainability of the entire tin test interval at fixed rms radius
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

/-- All energies tested in the consistency theorem occur at the stated
central radius. Mass is one, d is inverse alpha and c is the reduced
Compton wavelength in fm. The witness is a positive spherical charge,
with no assertion that it is a good nuclear model for any other purpose. -/
theorem tin_attainable {d c Δ : ℝ} (hd : d ∈ Icc 137.035999 137.036001)
    (hc : c ∈ Icc 386.15 386.17) (t : Δ ∈ Icc 0.000003782 0.000003790) :
    ∃ μ : Measure ℝ≥0, IsFiniteMeasure μ ∧ μ.real univ = 50 / d ∧
      Integrable (fun S : ℝ≥0 => (S : ℝ) ^ 2) μ ∧
      (∫ S : ℝ≥0, (S : ℝ) ^ 2 ∂μ) = μ.real univ * (4.625 / c) ^ 2 ∧
      finiteShift μ 1 = Δ ∧
      ∀ B : ℝ, B ≠ 0 → magneticG μ B 1 - diracG (μ.real univ) ∈ Ioo 0.00001413 0.00001447 := by
  let z := 50 / d
  have nd : 0 < d := by linarith only [hd.1]
  have nc : 0 < c := by linarith only [hc.1]
  have b : z ∈ Icc 0.3648676 0.3648677 := by
    rw [mem_Icc, show z = 50 / d by rfl, le_div_iff₀ nd, div_le_iff₀ nd]
    exact ⟨by linarith only [hd.2], by linarith only [hd.1]⟩
  have hz : 0 < z := by linarith only [b.1]
  have hu : z < 1 := by linarith only [b.2]
  let A := (4.625 / c : ℝ).toNNReal
  have e : (A : ℝ) = 4.625 / c := Real.coe_toNNReal _ (by positivity)
  have p : tinR < 4.625 / c := by
    rw [lt_div_iff₀ nc, tinR]
    linarith only [hc.2]
  have q := tinR_pos.trans p
  have i := shell_rises one_pos hz hu (mem_Ici.mpr tinR_pos.le) (mem_Ici.mpr q.le) p
  have h : root z + Δ ∈ Ioc (1 * root z) (orbital (singleShell z A) 1).E :=
    ⟨by linarith only [t.1], (add_le_add_right t.2 _).trans ((tin_shell b).trans i).le⟩
  obtain ⟨μ, m, v, j, r, l⟩ :=
    (rms_energy_range one_pos hz hu (show 0 < (A : ℝ) by rwa [e])).mpr h
  have f := orbital_spec μ one_pos (by rwa [v]) (by rwa [v])
  have y : finiteShift μ 1 = Δ := by
    rw [finiteShift, f.least.unique l, v, div_one, add_sub_cancel_left]
  rw [e] at r
  refine ⟨μ, m, v, j, by rwa [v], y, fun B hB => tin_consistency μ one_pos hB ?_ j ?_ (y ▸ t)⟩
  · rw [v]
    exact ⟨by linarith only [b.1], by linarith only [b.2]⟩
  rw [r, v, mul_one]
  have u := hc.1
  gcongr
  norm_num

end Zitter.BoundElectron
