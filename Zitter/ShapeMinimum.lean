/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.FamilySextic

/-!
# Testing a potential along the circle of fixed sum and spread

For an ordered positive triple the product is a local coordinate.
When the restriction of the potential is quadratic in that coordinate,
there is a strict local minimum exactly at a strictly convex vertex.
-/

noncomputable section
namespace Zitter.Spectroscopy
open Real

open Filter Topology
variable {x y z A B C : ℝ} {F : ℝ → ℝ → ℝ → ℝ}

/-- Strict local minimum with sum and pair sum fixed. All competitors
in a neighborhood on this circle must have strictly higher values. -/
def StrictShapeMin (F : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : Prop :=
  ∀ᶠ t : Fin 3 → ℝ in 𝓝 ![x, y, z], t ≠ ![x, y, z] →
    t 0 + t 1 + t 2 = x + y + z → t 0 * t 1 + t 1 * t 2 + t 2 * t 0 = x * y + y * z + z * x →
    F x y z < F (t 0) (t 1) (t 2)

private theorem vertex_required (hy : x < y) (hz : y < z)
    (h : ∀ᶠ t in 𝓝 x, t ≠ x →
      let u := x * y * z + (t - x) * (t - y) * (t - z)
      A + B * (x * y * z) + C * (x * y * z) ^ 2 < A + B * u + C * u ^ 2) :
    0 < C ∧ B + 2 * C * (x * y * z) = 0 := by
  let P (t : ℝ) := x * y * z + (t - x) * (t - y) * (t - z)
  let G (t : ℝ) := A + B * P t + C * P t ^ 2
  have dp : HasDerivAt P ((x - y) * (x - z)) x := by
    have e := hasDerivAt_id' x
    simpa [P] using ((((e.sub_const x).mul (e.sub_const y)).mul (e.sub_const z)).const_add
      (x * y * z))
  have dg : HasDerivAt G ((B + 2 * C * (x * y * z)) * (x - y) * (x - z)) x := by
    have q := ((dp.const_mul B).const_add A).add ((dp.pow 2).const_mul C)
    convert q using 1
    dsimp only [P]
    ring
  have hl : ∀ᶠ t in 𝓝 x, t ≠ x → G x < G t := by simpa [G,P] using h
  have hm : IsLocalMin G x := by
    change ∀ᶠ t in 𝓝 x, G x ≤ G t
    filter_upwards [hl] with t e
    exact (eq_or_ne t x).elim (by rintro rfl; exact le_rfl) (fun n => (e n).le)
  have he := (mul_eq_zero.mp ((mul_eq_zero.mp (hm.hasDerivAt_eq_zero dg)).resolve_right
    (sub_ne_zero.mpr (hy.trans hz).ne))).resolve_right (sub_ne_zero.mpr hy.ne)
  refine ⟨?_, he⟩
  obtain ⟨t, ht, e⟩ := (show ∀ᶠ t in 𝓝[>] x, x < t ∧ (t ≠ x → G x < G t) from
    eventually_mem_nhdsWithin.and (hl.filter_mono nhdsWithin_le_nhds)).exists
  have h₀ : P x = x * y * z := by simp [P]
  have q : G t - G x = C * (P t - x * y * z) ^ 2 := by
    unfold G
    rw [h₀]
    linear_combination (P t - x * y * z) * he
  by_contra! n
  linarith only [q, e ht.ne', mul_nonpos_of_nonpos_of_nonneg n (sq_nonneg (P t - x * y * z))]

/-- Strict local selection by a quadratic in the product requires positive
curvature and zero slope. The factor 216 is just a positive normalization. -/
theorem shape_minimum_iff (hy : x < y) (hz : y < z)
    (h : ∀ u v w : ℝ, u + v + w = x + y + z → u * v + v * w + w * u = x * y + y * z + z * x →
      216 * F u v w = A + B * (u * v * w) + C * (u * v * w) ^ 2) :
    StrictShapeMin F x y z ↔ 0 < C ∧ B + 2 * C * (x * y * z) = 0 := by
  have h₀ := h x y z rfl rfl
  constructor
  · intro hm
    refine vertex_required (A := A) hy hz ?_
    filter_upwards [triple_variation hy hz hm] with t ht
    obtain ⟨u, v, _, _, e, l, r, p⟩ := ht
    intro ne
    have n : ![t, u, v] ≠ ![x, y, z] := fun q => ne (congrFun q 0)
    have a : F x y z < F t u v := e n l r
    have b := h t u v l r
    rw [p] at b
    dsimp only
    linarith only [h₀, a, b]
  rintro ⟨hc, he⟩
  have c (i : Fin 3) := (continuous_apply i (A := fun _ : Fin 3 => ℝ)).continuousAt
    (x := ![x, y, z])
  unfold StrictShapeMin
  filter_upwards [(c 0).eventually_lt (c 1) hy,(c 1).eventually_lt (c 2) hz] with t hu hv
  intro ne l r
  let q := t 0 * t 1 * t 2
  have hn : q ≠ x * y * z := by
    intro hh
    obtain ⟨u, v, w⟩ := ordered_triple hy hz hu hv l r hh
    exact ne (by funext i; fin_cases i <;> assumption)
  have e : 216 * (F (t 0) (t 1) (t 2) - F x y z) = C * (q - x * y * z) ^ 2 := by
    rw [mul_sub, h _ _ _ l r, h₀]
    unfold q
    linear_combination (t 0 * t 1 * t 2 - x * y * z) * he
  linarith only [e, mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))]

/-- A nonconstant positive example and a constant counterexample on
each ordered circle. -/
theorem shape_minimum_controls (hy : x < y) (hz : y < z) :
    StrictShapeMin (fun u v w => (u * v * w - x * y * z) ^ 2) x y z ∧
      ¬ StrictShapeMin (fun _ _ _ => 0) x y z := by
  constructor
  · apply (shape_minimum_iff (A := 216 * (x * y * z) ^ 2)
      (B := -432 * (x * y * z)) (C := 216) hy hz (by intros; ring)).mpr
    exact ⟨by norm_num, by ring⟩
  rw [shape_minimum_iff (A := 0) (B := 0) (C := 0) hy hz (by intros; ring)]
  norm_num

end Zitter.Spectroscopy
