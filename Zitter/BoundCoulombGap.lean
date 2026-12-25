/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundShiftBound

/-!
# The point nucleus bounds the splitting of a spin doublet
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem slope_order (h : Channel k 1 e (point z) (dUpper g v b) (dSmall g v s c))
    (ha : 0 < t) (hu : t < 1) (hz : z = n * t)
    (hb : 0 < b) (hc : 0 < c) (hs : 0 < s) (hi : s * c ≤ b)
    (hg : g + 1 < n * root t) (hv : t < v) (he : e < root t) (hr : 0 < r) :
    let y := dSmall g v s c r / dUpper g v b r
    spinTurn (-n) r (ratio t) ≤ spinTurn k r y ∧
    spinLength k r y < spinLength (-n) r (ratio t) := by
  intro y
  have d := nodal_turn h hb hr
  have a := circular_turn n ha hu hr
  dsimp only at d
  unfold y
  rw [(nodal_range hb hc hs hr g v).1, d.1, d.2, a.1, a.2, ← hz]
  constructor
  · have p : 0 < (s * b + c) / ((r + b) ^ 2 + (s * r - c) ^ 2) := by positivity
    linarith only [he,p]
  have j := div_lt_div_of_pos_right hg hr
  rw [add_div] at j
  linarith only [j, hv, nodal_log_bound hb hr hi]

/-- A common comparison for positive sources and partially screened
points. The actual circular ratio lies below the reference angle. -/
theorem Channel.coulomb_gap_of (h : Channel k 1 e V P Q) (l : Regular P Q)
    (f : Channel (-(k + 1)) 1 E V A D)
    (p : ∀ r, 0 < r → 0 < P r) (j₀ : ∀ r, 0 < r → 0 < A r)
    (x : ∀ r, 0 < r → D r / A r ∈ Icc 0 (ratio (z / (k + 1))))
    (v : ∀ r, 0 < r → V r ≤ 0)
    (he : -1 < e) (hk : 1 ≤ k) (hz : 0 < z) (hu : z < 1)
    (hg : 0 < g) (hp : 0 < u)
    (a : g ^ 2 = k ^ 2 - z ^ 2) (d : u ^ 2 = k ^ 2 + 1 + 2 * g) :
    let t := z / (k + 1)
    let δ := root t - (g + 1) / u
    E - e ≤ δ ∧ (E - e = δ → ∀ r, 0 < r → D r / A r = ratio t) := by
  intro t δ
  let n := k + 1
  let b := nodalB k z g u
  let c := nodalC k u
  let s := z / (u + g + 1)
  let G := fun r => dSmall g (z / u) s c r / dUpper g (z / u) b r
  have kp := zero_lt_one.trans_le hk
  have n₀ : 0 < n := by unfold n; positivity
  have zt : z = n * t := (mul_div_cancel₀ _ n₀.ne').symm
  obtain ⟨ta,tb,bp,cp,si,bc,bt,j,i,y⟩ := pair_parameters hk hz hu hg hp a d
  obtain ⟨o,_,op⟩ := nodal_point hk hz hg hp a d
  refine h.shift_bound_of l v he p (F := fun r => D r / A r) (G := G) (W := point z)
    (E := E) (n := -n) (E₀ := root t) (e₀ := (g + 1) / u) (t := ratio t)
    (L := (max (c / b) s + ratio t) / (1 - ratio t * (c / b)))
    (fun _ hr => f.turn hr (j₀ _ hr)) (fun r hr => o.turn hr (op r hr)) ?_ x ?_ ?_
  · intro r hr
    exact (circular_turn n ta tb hr).1.trans (by rw [← zt])
  · intro r hr
    have rj := (nodal_range bp cp si.1 hr g (z / u)).2
    exact turnRatio_safe bp cp bt (turnRatio_back (x r hr).1 (x r hr).2).1 rj.1 rj.2
  intro r hr
  exact slope_order o ta tb zt bp cp si.1 bc j i y hr

/-- The comparison needs only the two nodeless states and monotonicity
of the potential and of the effective charge. The reference constants
are algebraic functions of k and z. Only the negative-branch
energy, not the charge, is compared with its reference. Equality pins the negative-index
ratio to its Coulomb value at every radius. -/
theorem Channel.coulomb_gap (h : Channel k 1 e V P Q) (l : Regular P Q)
    (f : Channel (-(k + 1)) 1 E V A D) (m : Regular A D)
    (p : ∀ r, 0 < r → 0 < P r) (q : ∀ r, 0 < r → 0 < A r ∧ 0 ≤ D r)
    (v : Source V) (w : root (z / (k + 1)) ≤ E)
    (he : -1 < e) (hk : 1 ≤ k) (hz : 0 < z) (hu : z < 1)
    (hg : 0 < g) (hp : 0 < u)
    (a : g ^ 2 = k ^ 2 - z ^ 2) (d : u ^ 2 = k ^ 2 + 1 + 2 * g) :
    let t := z / (k + 1)
    let δ := root t - (g + 1) / u
    E - e ≤ δ ∧ (E - e = δ → ∀ r, 0 < r → D r / A r = ratio t) := by
  have n₀ : 0 < k + 1 := by linarith only [hk]
  exact h.coulomb_gap_of l f p (fun _ hr => (q _ hr).1)
    (fun _ hr => f.circular_bound m n₀ (div_pos hz n₀)
      ((div_lt_one n₀).mpr (by linarith only [hu,hk])) q v w hr)
    (fun _ hr => v.nonpos hr) he hk hz hu hg hp a d

end Zitter.BoundElectron
