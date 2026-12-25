/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSnD

/-!
# Two paths from 3d to 1s in muonic tin
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k m z E e u v g b c s t r : ℝ} {V P Q A D : ℝ → ℝ}

variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ] {M K₁ K₂ L₁ L₂ δ C : ℝ}

/-- An exact test for any four line energies. All shifts of either 2p
level and the common 1s level cancel. The four residuals may be correlated. -/
theorem d_paths (S p q d f a b c t : ℝ)
    (k₁ : K₁ = p - S + a) (k₂ : K₂ = q - S + b)
    (l₁ : L₁ = d - p + c) (l₂ : L₂ = f - q + t) :
    K₂ + L₂ - (K₁ + L₁) = f - d + (b + t - (a + c)) := by
  rw [k₁, k₂, l₁, l₂]
  ring

/-- Table I of Heisse et al. (arXiv:2611.09242v1), transcribed in keV.
The box moves each experimental line by at most its quoted error. -/
theorem d_table :
    (3459.748 + 982.6 - (3414.352 + 1022.8) : ℝ) = 5.196 ∧
    (3459.90 + 982.75 - (3414.08 + 1022.60) : ℝ) = 5.970 ∧
    3459.748 + 0.095 + (982.6 + 0.2) - (3414.352 - 0.112 + (1022.8 - 0.2)) = (5.803 : ℝ) := by
  norm_num

/-- A conditional bound on *all* effects outside the static calculation.
M is the muon rest energy in keV, C its reduced Compton wavelength in fm.
The sixth root of the mean sixth charge moment is at most 5.4 fm.
The numbers are bounds, with no probability or independence interpretation. -/
theorem tin118_paths (mass : 105658 ≤ M) (length : 1.865 ≤ C)
    (hz : μ.real univ ∈ Icc 0.3648676 0.3648677)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 6) μ)
    (j : (∫ R : ℝ≥0, (R : ℝ) ^ 6 ∂μ) ≤ μ.real univ * (5.4 / C) ^ 6)
    (h : Channel 2 1 E (shells μ) P Q) (a : Regular P Q)
    (p : ∀ x, 0 < x → 0 < P x)
    (f : Channel (-3) 1 e (shells μ) A D) (b : Regular A D) (w : -1 < e)
    (v : K₂ + L₂ - (K₁ + L₁) = M * (e - E) + δ) :
    (K₂ + L₂ - (K₁ + L₁) ≤ 5.196 → δ < -0.636) ∧
    (3414.352 - 0.112 ≤ K₁ → K₂ ≤ 3459.748 + 0.095 →
      1022.8 - 0.2 ≤ L₁ → L₂ ≤ 982.6 + 0.2 → δ < -0.029) := by
  have d : 0 < C := by linarith
  have k : 5.4 / C ≤ 2.9 := (div_le_iff₀ d).mpr (by linarith only [length])
  have t := tin_d_splitting mass hz i
    (j.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) k 6)
      measureReal_nonneg)) h a p f b w
  constructor
  · intro u
    linarith only [v, u, t]
  intro k₁ k₂ l₁ l₂
  linarith only [v, k₁, k₂, l₁, l₂, t]

/-- Both reference levels exist at the same point source and meet every
wave and moment condition in the comparison. -/
theorem tin_d_example (hz : z ∈ Icc 0.3648676 0.3648677) :
    let μ := singleShell z 0
    μ.real univ = z ∧ Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 6) μ ∧
    (∫ R : ℝ≥0, (R : ℝ) ^ 6 ∂μ) = 0 ∧
    ∃ E e : ℝ, ∃ P Q A D : ℝ → ℝ,
      Channel 2 1 E (shells μ) P Q ∧ Regular P Q ∧ (∀ r, 0 < r → 0 < P r) ∧
      Channel (-3) 1 e (shells μ) A D ∧ Regular A D ∧ -1 < e := by
  intro μ
  have z₀ : 0 < z := by linarith only [hz.1]
  have p : 0 < z / 3 := by positivity
  have q : z / 3 < 1 := by linarith only [hz.2]
  obtain ⟨_, g, u, hg, hu, i, j, _⟩ := sn_d_parameters hz
  obtain ⟨h, a, b, _⟩ := d_point z₀ hg hu i j
  obtain ⟨f, c, _⟩ := circular_state (by norm_num : (1 : ℝ) ≤ 3) one_pos p q
  rw [mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)] at f
  have lift {k t : ℝ} {P Q : ℝ → ℝ} (d : Channel k 1 t (point z) P Q) :
      Channel k 1 t (shells μ) P Q := by
    refine ⟨d.index, fun r hr => ?_, fun r hr => ?_⟩
    · rw [show shells μ r = point z r from shells_atom z z₀ hr]
      exact d.upper r hr
    rw [show shells μ r = point z r from shells_atom z z₀ hr]
    exact d.lower r hr
  refine ⟨single_total z₀.le _, single_int _ _ _, ?_, _, _, _, _, _, _, lift h, a, b,
    lift f, c, by linarith only [root_pos p q]⟩
  simp only [μ, single_eval z₀.le, NNReal.coe_zero, zero_pow (by decide : 6 ≠ 0), mul_zero]

end Zitter.BoundElectron
