/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCartesianOverlap
import Zitter.SliceSobolev

/-!
# The probability of detection in any region of space
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open CorrelationCircle

/-- Normalized probability of the electron lying in a measurable region of
three-dimensional space, for an integrable state of positive probability. -/
def chance (ψ : Position → Column) (s : Set Position) :=
  (∫ x in s, waveCurrent (ψ x) 0) / probability ψ

theorem chance_limits {ψ : Position → Column} (h : 0 < probability ψ) :
    chance ψ ∅ = 0 ∧ chance ψ univ = 1 := by
  exact ⟨by simp [chance], by rw [chance, setIntegral_univ, ← probability, div_self h.ne']⟩

/-- Cauchy--Schwarz on the detector and its complement controls the change
in probability by the loss of fidelity. -/
theorem split_algebra {p q p' q' w w' N M : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hp' : 0 ≤ p') (hq' : 0 ≤ q') (n : 0 < N) (m : 0 < M)
    (hn : p + p' = N) (hm : q + q' = M)
    (a : w ^ 2 ≤ p * q) (b : w' ^ 2 ≤ p' * q') :
    (p / N - q / M) ^ 2 ≤ 1 - (w + w') ^ 2 / (N * M) := by
  have t : 2 * N * M * w * w' ≤ p * p' * M ^ 2 + q * q' * N ^ 2 := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    have v := mul_le_mul a b (sq_nonneg _) (mul_nonneg hp hq)
    linarith only [sq_nonneg (p * p' * M ^ 2 - q * q' * N ^ 2),
      mul_le_mul_of_nonneg_left v (show 0 ≤ 4 * (N * M) ^ 2 by positivity)]
  have j := mul_le_mul_of_nonneg_left (add_le_add a b) (mul_pos n m).le
  have k : p' = N - p := by linarith
  have l : q' = M - q := by linarith
  rw [k, l] at j t
  field_simp
  linarith only [j, t]

theorem detection_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g w : X → ℝ} (i : Integrable f μ) (j : Integrable g μ) (k : Integrable w μ)
    (p : ∀ x, 0 ≤ f x) (q : ∀ x, 0 ≤ g x)
    (n : 0 < ∫ x, f x ∂μ) (m : 0 < ∫ x, g x ∂μ)
    (h : ∀ x, w x ^ 2 ≤ f x * g x) (s : Set X) (hs : MeasurableSet s) :
    ((∫ x in s, f x ∂μ) / (∫ x, f x ∂μ) - (∫ x in s, g x ∂μ) / (∫ x, g x ∂μ)) ^ 2 ≤
      1 - (∫ x, w x ∂μ) ^ 2 / ((∫ x, f x ∂μ) * (∫ x, g x ∂μ)) := by
  have c (u : Set X) : (∫ x in u, w x ∂μ) ^ 2 ≤
      (∫ x in u, f x ∂μ) * (∫ x in u, g x ∂μ) :=
    SelfField.integral_sq_of_pointwise i.integrableOn j.integrableOn k.integrableOn p q h
  rw [← integral_add_compl hs k]
  exact split_algebra (integral_nonneg p) (integral_nonneg q) (integral_nonneg p)
    (integral_nonneg q) n m (integral_add_compl hs i) (integral_add_compl hs j) (c s) (c sᶜ)

variable {m E A : ℝ} {V S P Q U W : ℝ → ℝ}

theorem chance_estimate (h : Radial m E V P Q) (d : Regular P Q) (l : Localized P Q)
    (g : Radial m A S U W) (b : Regular U W) (j : Localized U W)
    (s : Set Position) (hs : MeasurableSet s) :
    (chance (spinor P Q spinUp) s - chance (spinor U W spinUp) s) ^ 2 ≤
      1 - waveFidelity (spinor P Q spinUp) (spinor U W spinUp) := by
  have pn : 0 < probability (spinor P Q spinUp) := by
    rw [(probability_eq _ _).1]
    exact mul_pos (by positivity) (h.weight_pos d l)
  have qn : 0 < probability (spinor U W spinUp) := by
    rw [(probability_eq _ _).1]
    exact mul_pos (by positivity) (g.weight_pos b j)
  have u (P Q : ℝ → ℝ) (x : Position) : 0 ≤ waveCurrent (spinor P Q spinUp x) 0 := by
    rw [(norms_3d _ _ _).1, radialNorm]
    positivity
  have t := detection_bound l.probability_int.1 j.probability_int.1
    (wave_pair_int h l g j).1 (u P Q) (u U W) pn qn (fun x => by
      rw [(norms_3d _ _ _).1, (norms_3d _ _ _).1]
      exact cross_bound _ _ _ _ _) s hs
  unfold waveFidelity
  simp_rw [wave_pair]
  rw [integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact t

end Zitter.BoundElectron
