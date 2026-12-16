/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfScalar

/-!
# How much freedom is there in a spherical density?

The quantity R²ρ is constant on each closed line. Every such line
meets R = 2. If the density agrees on spheres this specifies the
whole profile up to a single multiplier.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

variable {x : Spacetime} {t r g : ℝ} {y : Space}
open Real (pi_pos)

open Real
variable {k : ℕ} {j : Fin 4} {u v z : ℂ}

/-- Round number density about the center of the prescribed field on
one time slice. Equal R = 1 + |x|² is equivalent to equal radii. -/
def RadialDensity (ψ : Spinor) (t : ℝ) : Prop :=
  ∀ x w : Spacetime, x 0 = t → w 0 = t → lossDen x = lossDen w →
    waveCurrent (ψ x) 0 = waveCurrent (ψ w) 0

theorem radial_lossClock (m t : ℝ) : RadialDensity (lossClock m) t := by
  intro x w _ _ h
  rw [lossClock_density, lossClock_density, h]

theorem nonradial_linear (m t : ℝ) : ¬RadialDensity (hopfMix m 1 0 0 0) t := by
  intro h
  let x := slice t ![1,0,0]
  let w := slice t ![0,0,1]
  have p : hopfU x = 1 := by apply Complex.ext <;> norm_num [x, slice, hopfU, lossDen]
  have q : hopfU w = 0 := by apply Complex.ext <;> simp [w, slice, hopfU]
  have k := h x w rfl rfl (by simp [x, w, lossDen, slice])
  apply (lossClock_density_pos m x).ne'
  simpa [hopfMix_density, hopfLinear, p, q] using k

/-- The missing axis contributes no extra freedom for continuous
functions on the slice. -/
theorem off_axis_ext {E : Type} [TopologicalSpace E] [T2Space E]
    {f h : Spacetime → E} (df : Continuous f) (dh : Continuous h)
    (he : ∀ w : Spacetime, w 0 = t → hopfU w ≠ 0 → f w = h w) (ht : x 0 = t) :
    f x = h x := by
  by_cases hx : x 1 = 0
  · let p (s : ℝ) := x + s • basis 1
    have k : Continuous p := continuous_const.add (continuous_id.smul continuous_const)
    have b : ∀ᶠ s in 𝓝[>] (0:ℝ), f (p s) = h (p s) := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact he _ (by simp [p, basis, ht]) (hopfU_ne_zero
        (by simpa [p, basis, hx] using (show 0 < s from hs).ne'))
    have e := tendsto_nhds_unique_of_eventuallyEq
      ((df.comp k).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((dh.comp k).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) b
    simpa [p] using e
  exact he x ht (hopfU_ne_zero hx)

theorem hopf_aligned_at
    (hq : q ≠ 0) (hg : 0 < g) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0))
    (ht : x 0 = t) : spinComponents ψ x 1 = 0 ∧ spinComponents ψ x 3 = 0 := by
  have h := hopf_spin_alignment hq hg hψ zero hi (fun i => x i.succ)
  rwa [← ht, slice_space] at h

theorem hopfScalar_norm_orbit
    (hq : q ≠ 0) (hg : 0 < g) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0))
    (hj : j = 0 ∨ j = 2) (ht : x 0 = t) (hx : hopfU x ≠ 0) (s : ℝ) :
    ‖hopfScalar ψ j (hopfOrbit x s)‖ = ‖hopfScalar ψ j x‖ := by
  have p : Complex.exp (↑(g-3) * Complex.I * s) =
      Complex.exp (↑((g-3)*s) * Complex.I) := by
    rw [Complex.ofReal_mul, mul_right_comm]
  rw [hopfScalar_orbit hq hg hψ zero hi hj ht hx, p, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul]

theorem hopf_density_orbit
    (hq : q ≠ 0) (hg : 0 < g) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0))
    (ht : x 0 = t) (hx : hopfU x ≠ 0) (s : ℝ) :
    lossDen (hopfOrbit x s) ^ 2 * waveCurrent (ψ (hopfOrbit x s)) 0 =
      lossDen x ^ 2 * waveCurrent (ψ x) 0 := by
  rw [← hopfScalar_density (hopf_aligned_at hq hg hψ zero hi ((hopfOrbit_time x s).trans ht)),
    ← hopfScalar_density (hopf_aligned_at hq hg hψ zero hi ht),
    hopfScalar_norm_orbit hq hg hψ zero hi (.inl rfl) ht hx,
    hopfScalar_norm_orbit hq hg hψ zero hi (.inr rfl) ht hx]

end Zitter.SelfField
