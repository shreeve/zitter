/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PlanarComparison
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# A cancellation in the planar Maxwell--Dirac system

Write a,b for the sum and difference of the two real amplitudes,
h,k for the light-cone combinations of the two potentials, and
p,l for their slopes. The cross terms in the derivative of
a²/k + b²/h cancel even for very large potentials.
-/
noncomputable section
namespace Zitter.SelfField
open Set Filter Topology Real

private abbrev State := Fin 6 → ℝ
variable {m q s t T : ℝ} {z : State} {u : ℝ → State}

/-- The stationary planar system, ordered as (a,b,h,k,h',k').
Here h = -q(A⁰+A²), k = -q(A⁰-A²) and ℏ = c = 1. -/
def planarSystem (m q : ℝ) (z : State) : State :=
  ![m*z 0-z 3*z 1, z 2*z 0-m*z 1, z 4, z 5, q^2*z 1^2, q^2*z 0^2]

/-- A unit central density with a fixed first wave derivative independent
of m, q and the initial slope w. The 1 sets a coordinate scale for this example. -/
def planarSeed (m w : ℝ) : State := ![1,1,m,m+1,w,-w]

theorem planar_system_examples (m q w : ℝ) :
    planarSystem m q 0 = 0 ∧
    planarSystem m q (planarSeed m w) = ![-1,0,w,-w,q^2,q^2] := by
  constructor <;> funext i <;> fin_cases i <;>
    norm_num [planarSystem, planarSeed]

theorem planar_smooth (m q : ℝ) (n : ℕ) : ContDiff ℝ n (planarSystem m q) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ n fun x : State => m*x 0 - x 3*x 1
    fun_prop
  · change ContDiff ℝ n fun x : State => x 2*x 0 - m*x 1
    fun_prop
  · exact contDiff_apply ℝ (fun _ : Fin 6 => ℝ) (4 : Fin 6)
  · exact contDiff_apply ℝ (fun _ : Fin 6 => ℝ) (5 : Fin 6)
  · change ContDiff ℝ n fun x : State => q^2 * x 1^2
    fun_prop
  · change ContDiff ℝ n fun x : State => q^2 * x 0^2
    fun_prop

theorem planar_components (d : HasDerivAt u (planarSystem m q (u s)) s) :
    HasDerivAt (fun y => u y 0) (m*u s 0-u s 3*u s 1) s ∧
    HasDerivAt (fun y => u y 1) (u s 2*u s 0-m*u s 1) s ∧
    HasDerivAt (fun y => u y 2) (u s 4) s ∧
    HasDerivAt (fun y => u y 3) (u s 5) s ∧
    HasDerivAt (fun y => u y 4) (q^2*u s 1^2) s ∧
    HasDerivAt (fun y => u y 5) (q^2*u s 0^2) s := by
  have h := hasDerivAt_pi.mp d
  exact ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩

theorem planar_outward (h : 0 < u 0 2) (k : 0 < u 0 3)
    (p : u 0 4 = 0) (l : u 0 5 = 0)
    (d : ∀ y ∈ Icc (-t) t, HasDerivAt u (planarSystem m q (u y)) y)
    (hs : s ∈ Icc (-t) t) :
    0 < u s 2 ∧ 0 < u s 3 ∧ (0 ≤ s → 0 ≤ u s 4 ∧ 0 ≤ u s 5) ∧
      (s ≤ 0 → u s 4 ≤ 0 ∧ u s 5 ≤ 0) := by
  have a := planar_floor (g := fun x => u x 4) hs p
    (fun y hy => (planar_components (d y hy)).2.2.1)
    (fun y hy => (planar_components (d y hy)).2.2.2.2.1) (fun _ _ => by positivity)
  have b := planar_floor (g := fun x => u x 5) hs l
    (fun y hy => (planar_components (d y hy)).2.2.2.1)
    (fun y hy => (planar_components (d y hy)).2.2.2.2.2) (fun _ _ => by positivity)
  exact ⟨h.trans_le a.1,k.trans_le b.1,fun e => ⟨a.2.1 e,b.2.1 e⟩,
    fun e => ⟨a.2.2 e,b.2.2 e⟩⟩

/-- A weighted amplitude. Only used with strictly positive potentials. -/
def planarWeight (z : State) : ℝ := z 0 ^ 2 / z 3 + z 1 ^ 2 / z 2

theorem planar_weight_examples (hm : 0 < m) (w : ℝ) :
    planarWeight 0 = 0 ∧ 0 < planarWeight (planarSeed m w) := by
  constructor
  · simp [planarWeight]
  change 0 < (1 : ℝ) ^ 2 / (m + 1) + 1 ^ 2 / m
  positivity

private def growth (m : ℝ) (z : State) :=
  2*m*(z 0^2/z 3 - z 1^2/z 2) - z 0^2*z 5/z 3^2 - z 1^2*z 4/z 2^2

private theorem weight_derivative (h : 0 < u s 2) (k : 0 < u s 3)
    (d : HasDerivAt u (planarSystem m q (u s)) s) :
    HasDerivAt (fun y => planarWeight (u y)) (growth m (u s)) s := by
  obtain ⟨a,b,p,l,_⟩ := planar_components d
  convert (((a.fun_pow 2).fun_div l k.ne').fun_add ((b.fun_pow 2).fun_div p h.ne')) using 1
  · rfl
  unfold growth
  field_simp
  ring

private theorem ratio_bound {x b p c : ℝ} (h : 0 < b) (hp : -c * b ≤ p) :
    -c * (x^2 / b) ≤ x^2 * p / b^2 := by
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg x)]

/-- If the inward slopes relative to their potentials are bounded
by c, the wave grows relative to the potentials at rate at most
2m+c, independently of the charge. -/
theorem planar_weight_bound {c : ℝ} (hm : 0 ≤ m) (hc : 0 ≤ c)
    (h : 0 < u 0 2) (k : 0 < u 0 3)
    (r : ∀ {y}, y ∈ Icc (-t) t → 0 < u y 2 ∧ 0 < u y 3 ∧
        (0 ≤ y → -c * u y 2 ≤ u y 4 ∧ -c * u y 3 ≤ u y 5) ∧
        (y ≤ 0 → u y 4 ≤ c * u y 2 ∧ u y 5 ≤ c * u y 3))
    (d : ∀ y ∈ Icc (-t) t, HasDerivAt u (planarSystem m q (u y)) y)
    (hs : s ∈ Icc (-t) t) (ht : t ≤ T) :
    0 < u s 2 ∧ 0 < u s 3 ∧
      planarWeight (u s) ≤ planarWeight (u 0) * exp ((2*m+c)*T) := by
  refine ⟨(r hs).1, (r hs).2.1, ?_⟩
  have g (x) (hx : x ∈ Icc (-t) t) :=
    weight_derivative (r hx).1 (r hx).2.1 (d x hx)
  apply planar_exp_bound hs ht (by positivity) (by unfold planarWeight; positivity) g
  intro x hx
  obtain ⟨a,b,e,f⟩ := r hx
  have i : 0 ≤ m * (u x 0^2/u x 3) := by positivity
  have j : 0 ≤ m * (u x 1^2/u x 2) := by positivity
  unfold growth planarWeight
  constructor
  · intro y
    obtain ⟨p,l⟩ := e y
    have i₁ := ratio_bound (x := u x 0) b l
    have i₂ := ratio_bound (x := u x 1) a p
    linarith only [j,i₁,i₂]
  · intro y
    obtain ⟨p,l⟩ := f y
    have i₁ := ratio_bound (x := u x 0) (c := c) (p := -u x 5) b (by linarith only [l])
    have i₂ := ratio_bound (x := u x 1) (c := c) (p := -u x 4) a (by linarith only [p])
    simp only [mul_neg,neg_div] at i₁ i₂
    linarith only [i,i₁,i₂]

end Zitter.SelfField
