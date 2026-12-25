/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundScreenCore

/-!
# Screening and the Coulomb gap at fixed upper energy
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {Z q a₀ E₀ e₀ : ℝ} {W F G Y : ℝ → ℝ}

theorem ForceBand.reverse_bound {C : ℝ} (v : ForceBand Z z V)
    (h : Channel k 1 e V P Q) (l : Regular P Q)
    (f : Channel (-(k + 1)) 1 E V A D) (m : Regular A D)
    (p : ∀ r, 0 < r → 0 < P r) (j : ∀ r, 0 < r → 0 < A r ∧ D r ≤ A r ∧ 0 ≤ D r)
    (he : 0 ≤ e) (hk : 1 ≤ k) (hq : 0 < q) (hj : q ≤ Z)
    (a : E = root (q / (k + 1))) (hg : 0 < g) (hp : 0 < u)
    (w : g ^ 2 = k ^ 2 - q ^ 2) (d : u ^ 2 = k ^ 2 + 1 + 2 * g)
    (lower : ∀ r, 0 < r → ratio (q / (k + 1)) ≤ D r / A r)
    (core : Tendsto (effective V) (𝓝[>] 0) (𝓝 C)) (i₀ : q ≤ C) (i₁ : C < 1)
    (inner : ∀ᶠ r in 𝓝[>] 0, turnRatio (D r / A r) (ratio (q / (k + 1))) ≤ (C - q) / (k + 1)) :
    e ≤ (g + 1) / u ∧ (e = (g + 1) / u → ∀ r, 0 < r → D r / A r = ratio (q / (k + 1))) := by
  let n := k + 1
  let t := ratio (q / n)
  let b := nodalB k q g u
  let c := nodalC k u
  let s := q / (u + g + 1)
  let F := fun r => D r / A r
  let G := fun r => dSmall g (q / u) s c r / dUpper g (q / u) b r
  let B := fun r => turnRatio t (F r)
  let R := fun r => turnRatio (G r) (B r)
  let H := fun r => spinTurn (-n) r (F r) - spinTurn k r (R r) -
    (spinTurn (-n) r t - spinTurn k r (G r))
  have kp := zero_lt_one.trans_le hk
  have np : 2 ≤ n := by unfold n; linarith
  have n₀ : 0 < n := by linarith only [np]
  have qt : q = n * (q / n) := (mul_div_cancel₀ _ n₀.ne').symm
  have qu := hj.trans_lt v.subcritical
  obtain ⟨ta,tb,bp,cp,si,bc,_,g₀,i,y⟩ := pair_parameters hk hq qu hg hp w d
  obtain ⟨o,_,op⟩ := nodal_point hk hq hg hp w d
  have dist (r : ℝ) (hr : 0 < r) := v.displacement np f m j a hq hj hr (lower _ hr)
  have rot (r : ℝ) (hr : 0 < r) := screen_rotation (dist r hr).1 (dist r hr).2.1
    (dist r hr).2.2.1 (nodal_range bp cp si.1 hr g (q / u)).2.1
    ((nodal_range bp cp si.1 hr g (q / u)).2.2.trans si.2.le)
  have step (r : ℝ) (hr : 0 < r) : HasDerivAt R
      ((1 + R r ^ 2) * ((g + 1) / u - V r + spinTurn k r (R r) + H r)) r := by
    have x : spinTurn (-n) r t = -(E - point q r) := by
      unfold t
      rw [a, (circular_turn n ta tb hr).1, ← qt]
    have b₁ := shift_slope (f.turn hr (j r hr).1) (o.turn hr (op r hr)) x
      (rot r hr).1 (rot r hr).2.2.1
    dsimp only at b₁
    rw [sub_sub_cancel] at b₁
    exact b₁
  have sign (r : ℝ) (hr : 0 < r) : H r ≤ 0 ∧ (H r = 0 → F r = t) := by
    obtain ⟨_,_,_,an,_,ad⟩ := dist r hr
    have u₁ : B r ≤ 0 := by
      rw [show B r = -turnRatio (F r) t from turnRatio_flip _ _]
      exact neg_nonpos.mpr an
    have u₂ : -B r ≤ (k + 1 / 2) / r := by
      rw [show B r = -turnRatio (F r) t from turnRatio_flip _ _,neg_neg,
        show k + 1 / 2 = n - 1 / 2 by unfold n; ring]
      exact ad
    obtain ⟨_,j₁,j₂,j₃,j₄,_⟩ := rot r hr
    have l₁ := (slope_order o ta tb qt bp cp si.1 bc g₀ i y hr).1
    have z₁ := screen_error j₁ j₂ u₁ u₂ l₁ (screened_slope hk hq qu hg hp w d hr)
    dsimp only at z₁
    rw [j₃] at z₁
    exact ⟨z₁.1,fun t₁ => j₄ (z₁.2 t₁)⟩
  have ends := v.ends (F := G) (G := B) core hk he i₀ i₁ hg bp cp si.1
    (mul_div_cancel₀ _ (by positivity : g + k ≠ 0)) (fun _ hr =>
      (nodal_range bp cp si.1 hr g (q / u)).1) (by
        filter_upwards [inner] with r hr
        rw [show B r = -turnRatio (F r) t from turnRatio_flip _ _]
        exact neg_le_neg hr)
    (fun r hr => ⟨(rot r hr).2.2.1,(rot r hr).2.2.2.2.2.2⟩)
  have result := h.reverse_trial l p v.cont step
    (a := (max (c / b) 1 + 1) / (2 / 3)) (fun r hr => (rot r hr).2.2.2.2.2.1)
    (fun r hr => (sign r hr).1) ends.1 ends.2
  exact ⟨result.1,fun h₁ r hr => (sign r hr).2 (result.2 h₁ r hr)⟩

/-- In a screened field, the point reproducing E maximizes e, so
the same matched point gives a *lower* bound for the spin splitting.
A tie forces the entire higher-state ratio to be constant. -/
theorem Screened.pair (v : Screened Z z V)
    (h : Channel k 1 e V P Q) (l : Regular P Q)
    (f : Channel (-(k + 1)) 1 E V A D) (m : Regular A D)
    (p : ∀ r, 0 < r → 0 < P r) (j : ∀ r, 0 < r → 0 < A r ∧ D r ≤ A r ∧ 0 ≤ D r)
    (he : 0 ≤ e) (hk : 1 ≤ k) (hq : 0 < q) (hj : q ≤ Z)
    (a : E = root (q / (k + 1))) (hg : 0 < g) (hp : 0 < u)
    (w : g ^ 2 = k ^ 2 - q ^ 2) (d : u ^ 2 = k ^ 2 + 1 + 2 * g) :
    e ≤ (g + 1) / u ∧ (e = (g + 1) / u → ∀ r, 0 < r → D r / A r = ratio (q / (k + 1))) := by
  have np : 0 < k + 1 := by linarith
  have y (r : ℝ) (hr : 0 < r) := v.lower np f m (fun _ t => ⟨(j _ t).1,(j _ t).2.2⟩)
    (div_pos hq np) ((div_lt_one np).mpr (by linarith only [hk,hj,v.subcritical])) a hr
  apply v.toForceBand.reverse_bound h l f m p j he hk hq hj a hg hp w d y
    v.core hj v.subcritical
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (v.displacement (by linarith only [hk]) f m j a hq hj hr (y _ hr)).2.2.2.2.1

end Zitter.BoundElectron
