/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.SymmetricSlice

/-!
# No isolated minimum at three distinct entries through degree five

Keep the sum and pair sum fixed. Near an ordered triple the first
entry remains a free coordinate. Varying it changes the product to
first order, so local minimality forces the affine slope to vanish.
This says nothing about nonsymmetric terms or multicomponent fields.
-/

noncomputable section
namespace Zitter.Spectroscopy
open Real

open Filter Topology MvPolynomial
private abbrev Potential := MvPolynomial (Fin 3) ℝ
variable {x y z : ℝ} {V : Potential}

/-- Vary the first coordinate, solving a quadratic for the other two.
The product changes by exactly (t-x)(t-y)(t-z). -/
theorem triple_variation (hy : x < y) (hz : y < z)
    {P : (Fin 3 → ℝ) → Prop} (hP : ∀ᶠ v in 𝓝 ![x, y, z], P v) :
    ∀ᶠ t in 𝓝 x, ∃ u v : ℝ, t < u ∧ u < v ∧ P ![t, u, v] ∧
      t + u + v = x + y + z ∧ t * u + u * v + v * t = x * y + y * z + z * x ∧
      t * u * v = x * y * z + (t - x) * (t - y) * (t - z) := by
  let s (t : ℝ) := x + y + z - t
  let p (t : ℝ) := x * y + y * z + z * x - t * s t
  let D (t : ℝ) := s t ^ 2 - 4 * p t
  let U (t : ℝ) := (s t - √(D t)) / 2
  let W (t : ℝ) := (s t + √(D t)) / 2
  have d : D x = (z - y) ^ 2 := by unfold D p s; ring
  have ds : √(D x) = z - y := by rw [d, sqrt_sq (sub_nonneg.mpr hz.le)]
  have e : U x = y := by unfold U; rw [ds]; unfold s; ring
  have f : W x = z := by unfold W; rw [ds]; unfold s; ring
  have cd : ContinuousAt D x := by unfold D p s; fun_prop
  have cu : ContinuousAt U x := by unfold U s; fun_prop
  have cw : ContinuousAt W x := by unfold W s; fun_prop
  have cv : ContinuousAt (fun t => ![t,U t,W t]) x := by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i
    · exact continuousAt_id
    · exact cu
    · exact cw
  have hc : ∀ᶠ t in 𝓝 x, P ![t,U t,W t] := cv.tendsto.eventually (by simpa [e, f] using hP)
  have h₁ := continuousAt_id.eventually_lt cu (show x < U x by rwa [e])
  have h₂ := cu.eventually_lt cw (by rwa [e, f])
  have hx : 0 < D x := by rw [d]; exact sq_pos_of_ne_zero (sub_ne_zero.mpr hz.ne')
  have h₃ := cd.tendsto.eventually (lt_mem_nhds hx)
  filter_upwards [hc, h₁, h₂, h₃] with t ht htu huv hdt
  refine ⟨U t,W t, htu, huv, ht, ?_, ?_, ?_⟩
  · unfold U W s
    ring
  · have h := sq_sqrt (le_of_lt (show 0 < D t from hdt))
    unfold U W
    linear_combination (norm := (unfold D p s; ring)) -h / 4
  have h := sq_sqrt (le_of_lt (show 0 < D t from hdt))
  unfold U W
  linear_combination (norm := (unfold D p s; ring)) -t * h / 4

/-- A local minimum even just along the fixed sum and pair sum forces
the same value on the entire real level set, including the permutations.
The variables are ordered only to specify a chamber. -/
theorem symmetric_flat (hs : V.IsSymmetric) (hd : V.totalDegree ≤ 5)
    (hy : x < y) (hz : y < z)
    (hm : ∀ᶠ v in 𝓝 ![x, y, z], v 0 + v 1 + v 2 = x + y + z →
      v 0 * v 1 + v 1 * v 2 + v 2 * v 0 = x * y + y * z + z * x → eval ![x, y, z] V ≤ eval v V) :
    ∀ u v w : ℝ, u + v + w = x + y + z → u * v + v * w + w * u = x * y + y * z + z * x →
      eval ![u, v, w] V = eval ![x, y, z] V := by
  obtain ⟨a, b, h⟩ := symmetric_five hs hd (x + y + z) (x * y + y * z + z * x)
  have h₀ := h x y z rfl rfl
  let g (t : ℝ) := a + b * (x * y * z + (t - x) * (t - y) * (t - z))
  have min : IsLocalMin g x := by
    change ∀ᶠ t in 𝓝 x, g x ≤ g t
    filter_upwards [triple_variation hy hz hm] with t ht
    obtain ⟨u, v, _, _, m, s, p, r⟩ := ht
    have e : eval ![x, y, z] V ≤ eval ![t, u, v] V := m s p
    rw [h₀, h t u v s p, r] at e
    simpa [g] using e
  have dg : HasDerivAt g (b * (x - y) * (x - z)) x := by
    have e := hasDerivAt_id' x
    have d := (((((e.sub_const x).mul (e.sub_const y)).mul (e.sub_const z)).const_add
      (x * y * z)).const_mul b).const_add a
    simpa [g, mul_assoc] using d
  have hb := (mul_eq_zero.mp ((mul_eq_zero.mp
    (min.hasDerivAt_eq_zero dg)).resolve_right
      (sub_ne_zero.mpr (hy.trans hz).ne))).resolve_right (sub_ne_zero.mpr hy.ne)
  intro u v w l r
  rw [h u v w l r, h₀, hb, zero_mul, zero_mul]

end Zitter.Spectroscopy
