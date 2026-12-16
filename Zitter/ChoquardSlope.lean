/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.WeakBranch

/-!
# The logarithmic slope of a positive radial Choquard profile

In the rescaled equations Δf = (1−2p)f and −Δp = f², set w = −f'/f and
M = −r²p'. Then w' = w² − 1 + 2p − 2w/r. The logarithmic slope cannot
have a peak followed by a trough. The proof only uses the displayed
Riccati equation, enclosed-charge monotonicity, Newton's bound p ≥ M/r,
regularity at zero, decay of p and the nonnegative slope of −log f.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology

variable {w p M : ℝ → ℝ} {r : ℝ}

private theorem flat_turn {d : ℝ} (high : IsLocalMax w r) (low : IsLocalMin w r)
    (hd : HasDerivAt (deriv w) d r) : d = 0 := by
  have h : w =ᶠ[𝓝 r] fun _ => w r := by
    have h₁ : ∀ᶠ x in 𝓝 r, w x ≤ w r := high
    have h₂ : ∀ᶠ x in 𝓝 r, w r ≤ w x := low
    exact (h₁.and h₂).mono fun _ h => le_antisymm h.1 h.2
  have e := h.deriv.deriv_eq
  simpa [hd.deriv] using e

private theorem turning_slope
    (ode : ∀ x, 0 < x → HasDerivAt w (w x ^ 2 - 1 + 2 * p x - 2 * w x / x) x)
    (field : ∀ x, 0 < x → HasDerivAt p (-M x / x ^ 2) x)
    (hr : 0 < r) (hz : deriv w r = 0) :
    HasDerivAt (deriv w) (2 * (w r - M r) / r ^ 2) r := by
  have hw : HasDerivAt w 0 r := hz ▸ (ode r hr).differentiableAt.hasDerivAt
  have h := ((((hw.pow 2).sub_const 1).add ((field r hr).const_mul 2)).sub
    ((hw.const_mul 2).div (hasDerivAt_id' r) hr.ne'))
  have e : deriv w =ᶠ[𝓝 r] fun x => w x ^ 2 - 1 + 2 * p x - 2 * w x / x := by
    filter_upwards [lt_mem_nhds hr] with x hx using (ode x hx).deriv
  convert h.congr_of_eventuallyEq e using 1
  ring

private theorem slope_recovers
    (cont : ContinuousOn w (Ici 0)) (pos : ∀ x, 0 < x → 0 ≤ w x)
    (ode : ∀ x, 0 < x → HasDerivAt w (w x ^ 2 - 1 + 2 * p x - 2 * w x / x) x)
    (tail : Tendsto p atTop (𝓝 0)) (hr : 0 < r) (h : w r < 1) :
    ∃ z, r < z ∧ w r < w z := by
  by_contra! no
  let δ := (1 - w r ^ 2) / 4
  have hd : 0 < δ := by
    dsimp [δ]
    nlinarith [pos r hr]
  obtain ⟨a, ha⟩ := eventually_atTop.mp ((eventually_gt_atTop r).and
    (tail.eventually (gt_mem_nhds hd)))
  have ar := (ha a le_rfl).1
  have ap := hr.trans ar
  let z := a + (w a + 1) / δ
  have az : a < z := by
    have := pos a ap
    exact lt_add_of_pos_right _ (by positivity)
  obtain ⟨x, hx, eq⟩ := exists_hasDerivAt_eq_slope w
    (fun t => w t ^ 2 - 1 + 2 * p t - 2 * w t / t) az
    (cont.mono fun t ht => ap.le.trans ht.1) (fun t ht => ode t (ap.trans ht.1))
  have xp := ap.trans hx.1
  have hxw := no x (ar.trans hx.1)
  have ub : (w z - w a) / (z - a) ≤ -δ := by
    rw [← eq]
    have hp : p x < δ := (ha x hx.1.le).2
    have hsq := pow_le_pow_left₀ (pos x xp) hxw 2
    have nn := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (pos x xp)) xp.le
    dsimp [δ] at *
    linarith
  have big := (div_le_iff₀ (sub_pos.mpr az)).mp ub
  have d : δ * (z - a) = w a + 1 := by
    dsimp [z]
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hd.ne']
  linarith [pos z (ap.trans az)]

/-- The Riccati equation of the positive, decreasing radial seed forces
−log f to be convex along rays. The displayed assumptions use only
w = −f'/f, p and the enclosed charge M. No eigenvalue gap is an input. -/
theorem choquard_slope
    (cont : ContinuousOn w (Ici 0)) (origin : w 0 = 0) (pos : ∀ x, 0 < x → 0 ≤ w x)
    (ode : ∀ x, 0 < x → HasDerivAt w (w x ^ 2 - 1 + 2 * p x - 2 * w x / x) x)
    (field : ∀ x, 0 < x → HasDerivAt p (-M x / x ^ 2) x)
    (shell : ∀ x, 0 < x → M x / x ≤ p x) (inc : MonotoneOn M (Ioi 0))
    (tail : Tendsto p atTop (𝓝 0)) :
    MonotoneOn w (Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  by_contra! bad
  obtain ⟨a, ha, high⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hy.le)
    (cont.mono Icc_subset_Ici_self)
  have ya : w y < w a := bad.trans_le (high (show x ∈ Icc 0 y from ⟨hx.le, hxy⟩))
  have ap : 0 < a := ha.1.lt_of_ne (by
    rintro rfl
    linarith [pos y hy])
  have ay : a < y := ha.2.lt_of_ne (by rintro rfl; exact lt_irrefl _ ya)
  have hmax := high.isLocalMax (Icc_mem_nhds ap ay)
  have da := ode a ap
  have ea := hmax.hasDerivAt_eq_zero da
  have za := da.deriv.trans ea
  have dda := turning_slope ode field ap za
  have ma : w a ≤ M a := by
    by_contra! lt
    have hpos : 0 < 2 * (w a - M a) / a^2 := by
      have := sub_pos.mpr lt
      positivity
    have hmin := isLocalMin_of_deriv_deriv_pos (dda.deriv.symm ▸ hpos) za da.continuousAt
    exact hpos.ne' (flat_turn hmax hmin dda)
  have small : w y < 1 := by
    have h := (div_le_div_of_nonneg_right ma ap.le).trans (shell a ap)
    have e : w a ≤ 1 := by
      rw [mul_div_assoc] at ea
      nlinarith
    exact ya.trans_le e
  obtain ⟨z, yz, zy⟩ := slope_recovers cont pos ode tail hy small
  obtain ⟨b, hb, low⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (ay.trans yz).le)
    (cont.mono fun _ ht => ap.le.trans ht.1)
  have by' : w b ≤ w y := low (show y ∈ Icc a z from ⟨ay.le, yz.le⟩)
  have ab : a < b := hb.1.lt_of_ne (by rintro rfl; exact not_lt.mpr by' ya)
  have bz : b < z := hb.2.lt_of_ne (by rintro rfl; exact not_lt.mpr by' zy)
  have bp := ap.trans ab
  have hmin := low.isLocalMin (Icc_mem_nhds ab bz)
  have db := ode b bp
  have zb := db.deriv.trans (hmin.hasDerivAt_eq_zero db)
  have ddb := turning_slope ode field bp zb
  have lt : w b < M b := (by'.trans_lt ya).trans_le (ma.trans (inc ap bp ab.le))
  have hneg : 2 * (w b - M b) / b^2 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (sub_neg.mpr lt)) (by positivity)
  have hmax' := isLocalMax_of_deriv_deriv_neg (ddb.deriv.symm ▸ hneg) zb db.continuousAt
  exact hneg.ne (flat_turn hmax' hmin ddb)

/-- Oppositely ordered radial quantities have nonpositive covariance.
Here and below the radial probability already contains the factor r²f². -/
theorem opposite_radial {μ : Measure ℝ} [IsProbabilityMeasure μ] {u : ℝ → ℝ}
    (support : ∀ᵐ r ∂μ, 0 < r) (hp : AntitoneOn p (Ioi 0)) (hu : MonotoneOn u (Ioi 0))
    (ip : Integrable p μ) (iu : Integrable u μ)
    (ipu : Integrable (fun r => p r * u r) μ) :
    (∫ r, p r * u r ∂μ) ≤ (∫ r, p r ∂μ) * ∫ r, u r ∂μ := by
  have e : ∀ᵐ x ∂μ, p x * u x + (∫ y, p y * u y ∂μ) ≤
      p x * (∫ y, u y ∂μ) + (∫ y, p y ∂μ) * u x := by
    filter_upwards [support] with x hx
    have h : ∀ᵐ y ∂μ, p x * u x + p y * u y ≤ p x * u y + p y * u x := by
      filter_upwards [support] with y hy
      rcases le_total x y with hxy | hyx
      · nlinarith [mul_nonneg (sub_nonneg.mpr (hp hx hy hxy))
          (sub_nonneg.mpr (hu hx hy hxy))]
      · nlinarith [mul_nonneg (sub_nonneg.mpr (hp hy hx hyx))
          (sub_nonneg.mpr (hu hy hx hyx))]
    have k := integral_mono_ae ((integrable_const _).add ipu)
      ((iu.const_mul _).add (ip.mul_const _)) h
    simp only [Pi.add_apply] at k
    rw [integral_add (integrable_const _) ipu, integral_add (iu.const_mul _) (ip.mul_const _),
      integral_const_mul (p x) u, integral_mul_const (u x) p] at k
    simpa using k
  have k := integral_mono_ae (ipu.add (integrable_const _))
    ((ip.mul_const _).add (iu.const_mul _)) e
  simp only [Pi.add_apply] at k
  rw [integral_add ipu (integrable_const _), integral_add (ip.mul_const _) (iu.const_mul _),
    integral_mul_const, integral_const_mul] at k
  simp only [integral_const, probReal_univ, one_smul] at k
  linarith

/-- Charge-weighted mean of p w² for the limiting radial equations.
The two means 2/3 and 1/3 come from the eigenvalue and dilation tests. -/
theorem slope_covariance {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (support : ∀ᵐ r ∂μ, 0 < r) (cont : ContinuousOn w (Ici 0)) (origin : w 0 = 0)
    (pos : ∀ x, 0 < x → 0 ≤ w x)
    (ode : ∀ x, 0 < x → HasDerivAt w (w x ^ 2 - 1 + 2 * p x - 2 * w x / x) x)
    (field : ∀ x, 0 < x → HasDerivAt p (-M x / x ^ 2) x)
    (shell : ∀ x, 0 < x → M x / x ≤ p x) (inc : MonotoneOn M (Ioi 0))
    (mass : ∀ x, 0 < x → 0 ≤ M x) (tail : Tendsto p atTop (𝓝 0))
    (ip : Integrable p μ) (iw : Integrable (fun r => w r ^ 2) μ)
    (ipw : Integrable (fun r => p r * w r ^ 2) μ)
    (hp : (∫ r, p r ∂μ) = 2 / 3) (hw : (∫ r, w r ^ 2 ∂μ) = 1 / 3) :
    (∫ r, p r * w r ^ 2 ∂μ) ≤ 2 / 9 := by
  have hi := choquard_slope cont origin pos ode field shell inc tail
  have hu : MonotoneOn (fun r => w r ^ 2) (Ioi 0) :=
    fun x hx _ hy e => pow_le_pow_left₀ (pos x hx) (hi hx hy e) 2
  have hd : DifferentiableOn ℝ p (Ioi 0) :=
    fun x hx => (field x hx).differentiableAt.differentiableWithinAt
  have down : AntitoneOn p (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0) hd.continuousOn (hd.mono interior_subset)
    intro x hx
    have px : 0 < x := interior_subset hx
    rw [(field x px).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mass x px)) (sq_nonneg _)
  have k := opposite_radial support down hu ip iw ipw
  rw [hp, hw] at k
  linarith

end Zitter.SelfField
