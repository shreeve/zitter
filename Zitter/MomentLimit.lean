/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ResponseProjection

/-!
# Identifying the coefficient with a one-sided magnetic-moment limit

The input family need only be defined for τ ≥ 0. The leading magnetic
integral is fixed by the seed equations, before any differentiability
of the higher modes is invoked.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology

namespace RadialResponse

variable {s : ℝ → RadialResponse} {r : ℝ}

/-- Angular mean of the unperturbed magnetic integrand including r². -/
def magneticSeed (r : ℝ) (s : RadialResponse) : ℝ :=
  2 * r ^ 2 * s.p * s.f * s.z / 3 + r ^ 2 * s.b * s.f ^ 2 / 3 - s.z ^ 2 / 6

/-- A boundary term combining the seed equation and dilation. -/
def leadingTerm (s : ℝ → RadialResponse) (r : ℝ) : ℝ :=
  let q := s r
  r * (r ^ 2 * q.p * q.f ^ 2 / 3 + q.f * q.z / 2 -
    (q.z ^ 2 - r ^ 2 * (1 - 2 * q.p) * q.f ^ 2 + 3 * q.f * q.z) / 3)

private theorem leading_derivative (hr : 0 < r) (eq : Follows s r) :
    HasDerivAt (leadingTerm s) (magneticSeed r (s r) + 1 / 2 * (r ^ 2 * (s r).f ^ 2)) r := by
  refine (unscale (u := leadingTerm s)
    (a := r * (magneticSeed r (s r) + 1 / 2 * (r ^ 2 * (s r).f ^ 2))) hr ?_).congr_deriv
      (mul_div_cancel_left₀ _ hr.ne')
  cases eq
  apply HasDerivAt.congr_deriv
  · dsimp only [leadingTerm]
    with_reducible response_diff
  simp only [rate, magneticSeed, mul_one]
  ring

/-- Exact cancellation of the leading term by a single radial derivative. -/
theorem leading_cancellation (eq : ∀ r, 0 < r → Follows s r)
    (start : Tendsto (leadingTerm s) (𝓝[>] 0) (𝓝 0))
    (last : Tendsto (leadingTerm s) atTop (𝓝 0))
    (hN : IntegrableOn (fun r => r ^ 2 * (s r).f ^ 2) (Ioi (0 : ℝ)))
    (hx : IntegrableOn (fun r => magneticSeed r (s r)) (Ioi (0 : ℝ))) :
    (∫ r in Ioi (0 : ℝ), magneticSeed r (s r)) = -(seedNorm s) / 2 := by
  have h₀ : leadingTerm s 0 = 0 := by simp [leadingTerm]
  have hc : ContinuousWithinAt (leadingTerm s) (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, h₀]
    exact start
  have he := integral_Ioi_of_hasDerivAt_of_tendsto hc
    (fun x h => leading_derivative h (eq x h)) (hx.add (hN.const_mul (1 / 2))) last
  rw [h₀, integral_add hx (hN.const_mul _), integral_const_mul] at he
  unfold seedNorm
  linarith

private theorem root_derivative :
    HasDerivAt (fun t : ℝ => (1 + Real.sqrt (1 - t))⁻¹) (1 / 8) 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).const_sub 1).sqrt (by norm_num)
  apply ((h.const_add 1).inv (by norm_num)).congr_deriv
  norm_num

/-- In τ = ε² the exact moment equation and the right derivatives
of the normalization N and magnetic integral X determine the quadratic
coefficient. H is the integrated lower spin-down weight. The hypothesis
on H needs only its leading quadratic term. -/
theorem moment_limit {B N X H : ℝ → ℝ} {n x h : ℝ}
    (hn : 0 < N 0) (cancel : X 0 = -N 0 / 2)
    (dN : HasDerivWithinAt N n (Ioi 0) 0) (dX : HasDerivWithinAt X x (Ioi 0) 0)
    (dH : Tendsto (fun t => H t / t ^ 2) (𝓝[>] 0) (𝓝 h))
    (moment : ∀ᶠ t in 𝓝[>] (0 : ℝ), Real.sqrt (1 - t) * N t * (B t - 1) =
      t * ((1 + Real.sqrt (1 - t))⁻¹ * N t + X t) - H t) :
    Tendsto (fun t => (B t - 1) / t ^ 2) (𝓝[>] 0)
      (𝓝 ((1 / 8 * N 0 + 1 / 2 * n + x - h) / N 0)) := by
  let G := fun t => (1 + Real.sqrt (1 - t))⁻¹ * N t + X t
  have dg : HasDerivWithinAt G (1 / 8 * N 0 + 1 / 2 * n + x) (Ioi 0) 0 := by
    apply ((root_derivative.hasDerivWithinAt.mul dN).add dX).congr_deriv
    norm_num
  have zero : G 0 = 0 := by
    unfold G
    rw [cancel]
    norm_num
    ring
  have slope := hasDerivWithinAt_iff_tendsto_slope.mp dg
  rw [show Ioi (0 : ℝ) \ {0} = Ioi 0 by ext; simp] at slope
  have w : Tendsto (fun t : ℝ => Real.sqrt (1 - t) * N t) (𝓝[>] 0) (𝓝 (N 0)) := by
    have hw : ContinuousAt (fun t : ℝ => Real.sqrt (1 - t)) 0 := by fun_prop
    simpa using (hw.continuousWithinAt (s := Ioi 0)).tendsto.mul dN.continuousWithinAt.tendsto
  refine ((slope.sub dH).div w hn.ne').congr' ?_
  filter_upwards [moment, self_mem_nhdsWithin, w.eventually (lt_mem_nhds hn)] with t hm ht hp
  change 0 < t at ht
  change 0 < Real.sqrt (1 - t) * N t at hp
  simp only [slope_def_field, zero, sub_zero]
  apply (div_eq_iff hp.ne').mpr
  change Real.sqrt (1 - t) * N t * (B t - 1) = t * G t - H t at hm
  field_simp
  linarith


/-- A negative fourth coefficient implies a strict deficit in the
absolute moment on a punctured right neighbourhood. This gives no
numerical lower bound on the size of that neighbourhood. -/
theorem eventual_deficit {B : ℝ → ℝ} {k : ℝ} (hk : k ≤ -1093 / 189000)
    (h : Tendsto (fun t => (B t - 1) / t ^ 2) (𝓝[>] 0) (𝓝 k)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < B t ∧ |B t| < 1 - t ^ 2 / 180 := by
  have small : Tendsto (fun t : ℝ => t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (continuousAt_id (x := (0:ℝ)))).pow 2
  have h' := h.mul small
  rw [mul_zero] at h'
  have gap : k < -1 / 180 := by linarith
  filter_upwards [self_mem_nhdsWithin, h.eventually (gt_mem_nhds gap),
    h'.eventually (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num))] with t ht hi lo
  change 0 < t at ht
  change (B t - 1) / t ^ 2 < -1 / 180 at hi
  change -1 < (B t - 1) / t ^ 2 * t ^ 2 at lo
  rw [div_mul_cancel₀ _ (by positivity)] at lo
  have bp : 0 < B t := by linarith
  refine ⟨bp, ?_⟩
  rw [abs_of_pos bp]
  linarith [(div_lt_iff₀ (sq_pos_of_pos ht)).mp hi]

/-- From the projected radial response and the differentiable moment
identity to the strict weak-branch sign. The ODEs, endpoint conditions,
integrability and the projection formulas are explicit inputs.
This does not assert existence, stability or a threshold coupling. -/
theorem weak_moment_sign {B N X H : ℝ → ℝ}
    (eq : ∀ r, 0 < r → Follows s r) (ends : SeedEnds s)
    (x₀ : Tendsto (spinW s) (𝓝[>] 0) (𝓝 0)) (y₀ : Tendsto (fieldW s) (𝓝[>] 0) (𝓝 0))
    (xEnd : Tendsto (spinW s) atTop (𝓝 0)) (yEnd : Tendsto (fieldW s) atTop (𝓝 0))
    (start : ∀ t, Tendsto (boundaryTerm t s) (𝓝[>] 0) (𝓝 0))
    (last : ∀ t, Tendsto (boundaryTerm t s) atTop (𝓝 0))
    (l₀ : Tendsto (leadingTerm s) (𝓝[>] 0) (𝓝 0))
    (lEnd : Tendsto (leadingTerm s) atTop (𝓝 0))
    (hN : IntegrableOn (fun r => r ^ 2 * (s r).f ^ 2) (Ioi (0 : ℝ)))
    (hX : IntegrableOn (fun r => magneticSeed r (s r)) (Ioi (0 : ℝ)))
    (hn : IntegrableOn (fun r => normRate r (s r)) (Ioi (0 : ℝ)))
    (hx : IntegrableOn (fun r => magneticRate r (s r)) (Ioi (0 : ℝ)))
    (hh : IntegrableOn (fun r => mixing r (s r)) (Ioi (0 : ℝ)))
    (norm : N 0 = seedNorm s)
    (seed : X 0 = ∫ r in Ioi (0 : ℝ), magneticSeed r (s r))
    (dN : HasDerivWithinAt N (∫ r in Ioi (0 : ℝ), normRate r (s r)) (Ioi 0) 0)
    (dX : HasDerivWithinAt X (∫ r in Ioi (0 : ℝ), magneticRate r (s r)) (Ioi 0) 0)
    (dH : Tendsto (fun t => H t / t ^ 2) (𝓝[>] 0) (𝓝 (∫ r in Ioi (0 : ℝ), mixing r (s r))))
    (moment : ∀ᶠ t in 𝓝[>] (0 : ℝ), Real.sqrt (1 - t) * N t * (B t - 1) =
      t * ((1 + Real.sqrt (1 - t))⁻¹ * N t + X t) - H t) :
    Tendsto (fun t => (B t - 1) / t ^ 2) (𝓝[>] 0) (𝓝 (fourth s)) ∧
      fourth s ≤ -1093 / 189000 ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < B t ∧ |B t| < 1 - t ^ 2 / 180 := by
  have hp : 0 < N 0 := norm.symm ▸ seedNorm_pos ends hN
  have he : X 0 = -N 0 / 2 := by rw [seed, norm, leading_cancellation eq l₀ lEnd hN hX]
  have h := moment_limit hp he dN dX dH moment
  obtain ⟨hi, hq⟩ := projected_integral hN hn hx hh
  rw [norm, ← hq] at h
  have hk := fourth_negative eq ends x₀ y₀ xEnd yEnd start last hN hi
  exact ⟨h, hk, eventual_deficit hk h⟩


/-- The physical coupling is a = √τ N(τ). The power and sign of the
coefficient persist under charge normalization. -/
theorem coupling_limit {B N : ℝ → ℝ} {k : ℝ} (hp : 0 < N 0)
    (hc : ContinuousWithinAt N (Ioi 0) 0)
    (h : Tendsto (fun t => (B t - 1) / t ^ 2) (𝓝[>] 0) (𝓝 k)) :
    Tendsto (fun t => (B t - 1) / (Real.sqrt t * N t) ^ 4) (𝓝[>] 0)
      (𝓝 (k / N 0 ^ 4)) := by
  refine (h.div (hc.tendsto.pow 4) (by positivity)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have e : Real.sqrt t ^ 4 = t ^ 2 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt ht.out.le]
  simp only [mul_pow, e, Pi.div_apply, div_div]

/-- A negative limit by itself cannot certify a fixed nonzero test
point. For every such point there is a polynomial with coefficient
−1 and a positive excess at that point. This is a control for the
limit argument alone, with no field equation. -/
theorem no_fixed_cutoff {u : ℝ} (hu : 0 < u) :
    ∃ B : ℝ → ℝ, Tendsto (fun t => (B t - 1) / t ^ 2) (𝓝[>] 0) (𝓝 (-1)) ∧
      1 < B u := by
  refine ⟨fun t => 1 + t ^ 2 * (-1 + 2 * t / u), ?_, ?_⟩
  · have h : ContinuousAt (fun t : ℝ => -1 + 2 * t / u) 0 := by fun_prop
    have e : Tendsto (fun t : ℝ => -1 + 2 * t / u) (𝓝[>] 0) (𝓝 (-1)) := by
      simpa using (h.continuousWithinAt (s := Ioi 0)).tendsto
    refine e.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    field_simp
    ring
  · dsimp only
    rw [mul_div_cancel_right₀ _ hu.ne']
    nlinarith [sq_pos_of_pos hu]

end RadialResponse
end Zitter.SelfField
