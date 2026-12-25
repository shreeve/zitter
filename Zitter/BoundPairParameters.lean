/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundNodalTurn

/-!
# Ordering the phase and amplitude slopes of a Coulomb doublet
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem pair_parameters (hk : 1 ≤ k) (hz : 0 < z) (hu : z < 1)
    (hg : 0 < g) (hp : 0 < u)
    (a : g ^ 2 = k ^ 2 - z ^ 2) (d : u ^ 2 = k ^ 2 + 1 + 2 * g) :
    let n := k + 1
    let t := z / n
    let c := nodalC k u
    let b := nodalB k z g u
    let s := z / (u + g + 1)
    0 < t ∧ t < 1 ∧ 0 < b ∧ 0 < c ∧ s ∈ Ioo (0 : ℝ) 1 ∧ b ≥ s * c ∧
    ratio t * c < b ∧ g + 1 < n * root t ∧ t < z / u ∧
    (g + 1) / u < root t := by
  intro n t c b s
  have k₀ := zero_lt_one.trans_le hk
  have n₀ : 0 < n := by unfold n; positivity
  have t₀ : 0 < t := div_pos hz n₀
  have t₁ : t < 1 := (div_lt_one n₀).mpr (by unfold n; linarith)
  have cp : 0 < c := by unfold c nodalC; positivity
  have bp : 0 < b := by unfold b nodalB nodalC; positivity
  have sp : 0 < s := by unfold s; positivity
  have i : g < k := by nlinarith only [hg,k₀,a,sq_pos_of_pos hz]
  have j : k < u := by nlinarith only [d,hg,hp,k₀]
  have q : u < n := by unfold n; nlinarith only [d,i,hp,k₀]
  have r := root_pos t₀ t₁
  have h : (n * root t) ^ 2 = n ^ 2 - z ^ 2 := by
    rw [mul_pow, root_sq t₀ t₁, mul_sub, ← mul_pow,
      show n * t = z by unfold t; field_simp, mul_one]
  have w : g + 1 < n * root t := by
    have f : (g + 1) ^ 2 < (n * root t) ^ 2 := by
      rw [h]
      unfold n
      nlinarith only [a,i]
    nlinarith only [f,hg,mul_pos n₀ r]
  have v := div_lt_div_of_pos_left hz hp q
  change t < z / u at v
  refine ⟨t₀,t₁,bp,cp,⟨sp,(div_lt_one (by positivity : 0 < u + g + 1)).mpr
    (by linarith)⟩,?_,?_,w,v,?_⟩
  · change z / (u + g + 1) * c ≤ z * c / (g + k)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  · change t / (1 + root t) * c < z * c / (g + k)
    rw [show t / (1 + root t) = z / (n * (1 + root t)) by rw [← div_div],
      div_mul_eq_mul_div]
    apply div_lt_div_of_pos_left (by positivity) (by positivity)
    linarith only [w, show n = k + 1 from rfl]
  have y : ((g + 1) / u) ^ 2 = 1 - (z / u) ^ 2 := by
    field_simp
    linear_combination a - d
  have l : 0 < (g + 1) / u := by positivity
  nlinarith only [l, r, root_sq t₀ t₁, y, t₀, v]

theorem nodal_log_bound (hb : 0 < b) (hr : 0 < r) (i : s * c ≤ b) :
    ((1 + s ^ 2) * r + b - s * c) / ((r + b) ^ 2 + (s * r - c) ^ 2) ≤ 1 / r := by
  rw [div_le_div_iff₀ (by positivity) hr]
  nlinarith only [mul_le_mul_of_nonneg_right i hr.le, sq_nonneg b, sq_nonneg c]

end Zitter.BoundElectron
