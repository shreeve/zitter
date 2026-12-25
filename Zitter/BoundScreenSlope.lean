/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundScreenSpin

/-!
# Controlling the relative rates of turning and decay
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {Z q a₀ E₀ e₀ : ℝ} {W F G Y : ℝ → ℝ}

theorem screened_slope_aux (hb : 0 < b) (hr : 0 < r) (hi : s * c ≤ b)
    (hg : 0 < (k + 1) * E - g - 1 - (k + 1 / 2) * (E - e)) (hv : t < v)
    (w : (k + 1 / 2) * (s * b + c) ≤
      ((k + 1) * E - g - (k + 1 / 2) * (E - e)) * (b ^ 2 + c ^ 2)) :
    let d := (r + b) ^ 2 + (s * r - c) ^ 2
    (k + 1 / 2) / r * ((s * b + c) / d - e + E) <
      (k + 1) * E / r - t - (g / r - v + ((1 + s ^ 2) * r + b - s * c) / d) := by
  intro d
  have dp : 0 < d := by unfold d; positivity
  have i : 0 ≤ d - (b ^ 2 + c ^ 2) := by
    unfold d
    linarith only [sq_nonneg r,sq_nonneg (s*r),mul_nonneg hr.le (sub_nonneg.mpr hi)]
  have y := mul_nonneg hg.le i
  have j := mul_pos (sub_pos.mpr hv) (mul_pos hr dp)
  apply lt_of_mul_lt_mul_right _ (mul_pos hr dp).le
  have m := mul_nonneg hr.le (sub_nonneg.mpr hi)
  field_simp
  unfold d at *
  linarith only [m,y,j,w]

/-- For opposite displacements the mere signs of the two slope
differences no longer suffice. The factor (k+1/2)/r also controls
the displacement of a screened circular wave. -/
theorem screened_slope (hk : 1 ≤ k) (hz : 0 < q) (hu : q < 1)
    (hg : 0 < g) (hp : 0 < u)
    (a : g ^ 2 = k ^ 2 - q ^ 2) (d : u ^ 2 = k ^ 2 + 1 + 2 * g)
    (hr : 0 < r) :
    let n := k + 1
    let t := q / n
    let y := dSmall g (q / u) (q / (u + g + 1)) (nodalC k u) r /
      dUpper g (q / u) (nodalB k q g u) r
    (k + 1 / 2) / r * (spinTurn k r y - spinTurn (-n) r (ratio t)) <
      spinLength (-n) r (ratio t) - spinLength k r y := by
  intro n t y
  let b := nodalB k q g u
  let c := nodalC k u
  let s := q / (u + g + 1)
  let e := (g + 1) / u
  have kp := zero_lt_one.trans_le hk
  have np : 0 < n := by unfold n; positivity
  obtain ⟨ta,tb,bp,cp,si,bc,_,_,i,f⟩ := pair_parameters hk hz hu hg hp a d
  obtain ⟨o,_⟩ := nodal_point hk hz hg hp a d
  obtain ⟨l,w⟩ := nodal_screen_constants hk hz hg hp a d
  obtain ⟨j,m⟩ := nodal_screen_room hg hp l f
  have v := nodal_turn o bp hr
  have x := circular_turn n ta tb hr
  dsimp only at v
  unfold y
  rw [(nodal_range bp cp si.1 hr g (q / u)).1,v.1,v.2,x.1,x.2,
    show n * (q / (k + 1)) = q from mul_div_cancel₀ _ np.ne']
  have p : (k + 1 / 2) * (s * b + c) ≤
      ((k + 1) * root t - g - (k + 1 / 2) * (root t - e)) * (b ^ 2 + c ^ 2) := by
    apply le_of_mul_le_mul_right _ hp
    change (k + 1 / 2) * u * (s * b + c) ≤ (k + 1) * (b ^ 2 + c ^ 2) at w
    change k + 1 ≤ (1 + ((k + 1) * root t - g - 1 - (k + 1 / 2) * (root t - e))) * u at m
    linarith only [w,mul_le_mul_of_nonneg_right m (add_nonneg (sq_nonneg b) (sq_nonneg c))]
  have r₀ := screened_slope_aux bp hr bc j i p
  dsimp only at r₀
  convert r₀ using 1
  ring

end Zitter.BoundElectron
