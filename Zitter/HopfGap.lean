/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HopfTransport

/-!
# The parallel derivative excludes weak fields

A pointwise Cauchy inequality and the same weighted cutoff exclude
all positive amplitudes below 9/4. This is already enough to
exclude the last spurious possibility after phase quantization.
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

theorem parallel_bound (x : Spacetime) (u : Fin 3 → ℂ) {v : ℂ}
    (h : ∑ i, (lossAxis x i.succ : ℂ) * u i = (3 - Complex.I * x 3) * v) :
    9 * ‖v‖ ^ 2 ≤ lossDen x ^ 2 * ∑ i, ‖u i‖ ^ 2 := by
  have d := norm_sum_le (Finset.univ : Finset (Fin 3))
    (fun i => (lossAxis x i.succ : ℂ) * u i)
  rw [h] at d
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at d
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin 3 => |lossAxis x i.succ|)
    (fun i => ‖u i‖)
  simp only [sq_abs, lossAxis_length] at cs
  have r := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) d 2
  rw [mul_pow] at r
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (r.trans cs)
  simp [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  nlinarith [sq_nonneg (x 3)]

theorem hopf_weak_component
    (hq : q ≠ 0) (hg : 0 < g) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0)) (small : 4 * g < 9)
    {j : Fin 4} (hj : j = 0 ∨ j = 2) (y : Space) :
    spinComponents ψ (slice t y) j = 0 := by
  have spin (u : Col) : (blockSpin 2).mulVec u j = (1 : ℝ) • u j := by
    rcases hj with rfl | rfl <;> simp [blockSpin, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  let f z := ‖spinComponents ψ (slice t z) j‖ ^ 2
  have s (z : Space) : 2 * ((9 - 4*g) / lossDen (slice t z) ^ 2 * f z) ≤
      spatialLaplacian f z := by
    have k := hopf_parallel (hψ.of_le (by decide)) zero
      (hopf_spin_alignment hq hg hψ zero hi) hj z
    let x := slice t z
    let u (i : Fin 3) := pauliMomentum q (hopfPotential q g) (spinComponents ψ) i x j
    have c : 9 * f z ≤ lossDen x ^ 2 * ∑ i, ‖u i‖ ^ 2 := parallel_bound x u k
    rw [frame_component_laplacian hq hψ zero j 1 spin]
    change _ ≤ 2 * ((∑ i, ‖u i‖ ^ 2) - _ * 1 * f z)
    have p := lossDen_pos x
    have b : 9 * f z / lossDen x ^ 2 ≤ ∑ i, ‖u i‖ ^ 2 := by
      rw [div_le_iff₀ (by positivity), mul_comm _ (lossDen x ^ 2)]
      exact c
    rw [mul_one]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [le_sub_iff_add_le]
    convert b using 1
    dsimp [x]
    ring
  have sg := sub_pos.mpr small
  have h := frame_component_flat hψ hi j (fun z =>
    le_trans (by unfold f; positivity) (s z)) y
  have b := (s y).trans_eq h
  by_contra hn
  have hz := norm_pos_iff.mpr hn
  have hp := lossDen_pos (slice t y)
  exact (not_lt.mpr b) (by unfold f; positivity)

/-- A continuous wave of nonzero total density cannot be supported
on the z-axis. This avoids using stereographic coordinates at infinity. -/
theorem off_axis_density (hψ : Continuous ψ) (charge : chargeAt ψ t ≠ 0) :
    ∃ y : Space, y 0 ≠ 0 ∧ waveCurrent (ψ (slice t y)) 0 ≠ 0 := by
  let f (y : Space) := waveCurrent (ψ (slice t y)) 0
  have e : ∃ y, f y ≠ 0 := by
    by_contra! h
    apply charge
    rw [← profile_charge]
    change (∫ y, f y) = 0
    simp [h]
  obtain ⟨y, hy⟩ := e
  by_cases h : y 0 = 0
  · let p (s : ℝ) := y + s • (Pi.single 0 1 : Space)
    have k : Continuous (fun s => f (p s)) :=
      ((current_continuous 0).comp (hψ.comp (smooth_slice t).continuous)).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    have k0 : f (p 0) ≠ 0 := by simpa [p] using hy
    have b : ∀ᶠ s in 𝓝[>] (0 : ℝ), f (p s) ≠ 0 :=
      (k.continuousAt.eventually_ne k0).filter_mono nhdsWithin_le_nhds
    obtain ⟨s, hs, hn⟩ := (b.and self_mem_nhdsWithin).exists
    exact ⟨p s, by simpa [p, h] using (show 0 < s from hn).ne', hs⟩
  exact ⟨y,h,hy⟩

theorem hopf_nonzero_component
    (hq : q ≠ 0) (hg : 0 < g) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (charge : chargeAt ψ t ≠ 0) :
    ∃ y : Space, y 0 ≠ 0 ∧ ∃ j : Fin 4, (j = 0 ∨ j = 2) ∧
      spinComponents ψ (slice t y) j ≠ 0 := by
  obtain ⟨y, hy, nz⟩ := off_axis_density hψ.continuous charge
  refine ⟨y, hy, ?_⟩
  have hi := Integrable.of_integral_ne_zero ((profile_charge ψ t).trans_ne charge)
  obtain ⟨d, e⟩ := hopf_spin_alignment hq hg hψ zero hi y
  by_contra! h
  have v : spinComponents ψ (slice t y) = 0 := by
    funext i
    fin_cases i
    · exact h 0 (.inl rfl)
    · exact d
    · exact h 2 (.inr rfl)
    · exact e
  have a := spinFrame_density (slice t y) (ψ (slice t y))
  change waveCurrent (spinComponents ψ (slice t y)) 0 = _ at a
  rw [v, density_sum_sq] at a
  exact mul_ne_zero (lossDen_pos _).ne' nz (by simpa using a.symm)

theorem hopf_lower_bound
    (hq : q ≠ 0) (hg : 0 < g) (hψ : ContDiff ℝ 2 ψ)
    (zero : ∀ y, spatialAction q (hopfPotential q g) ψ (slice t y) = 0)
    (charge : chargeAt ψ t ≠ 0) : 9 ≤ 4 * g := by
  obtain ⟨y, _, j, hj, hn⟩ := hopf_nonzero_component hq hg hψ zero charge
  have hi := Integrable.of_integral_ne_zero ((profile_charge ψ t).trans_ne charge)
  exact le_of_not_gt fun h => hn (hopf_weak_component hq hg hψ zero hi h hj y)

end Zitter.SelfField
