/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainNodes

/-!
# Optimal recovery of an integral from a noisy signed density

The observed function is f + e. The unknown f has n prescribed zero
moments and is supported on the pair interval. The error e is bounded
pointwise by a fixed envelope |W| and need not respect any sum rules.
Any (even nonlinear) map from observations to a number may compete.
One opposite pair of true densities yields identical observations and
certifies the smallest possible worst-case error.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop
open Polynomial

namespace Recovery

variable {K H W f : ℝ → ℝ} {n : ℕ} {r : ℝ}
    {A : (ℝ → ℝ) → ℝ}

/-- The integral against K in inverse spectral mass. -/
def readout (K f : ℝ → ℝ) : ℝ := ∫ v in Icc (0 : ℝ) 1, K v * f v

/-- Absolute error radius for a linear readout on an envelope |W|. -/
def radius (H W : ℝ → ℝ) : ℝ := variation (fun v => H v * W v)

/-- A guarantee for every admissible signal and every observation
error inside |W|. Centering by a fixed reference permits nonzero
prescribed moments provided they are known exactly. -/
def Accurate (K W : ℝ → ℝ) (n : ℕ) (A : (ℝ → ℝ) → ℝ) (r : ℝ) : Prop :=
  ∀ f e : ℝ → ℝ, IntegrableOn f (Icc 0 1) → (∀ v > 1 / 4, f v = 0) →
    (∀ k < n, (∫ v in Icc (0 : ℝ) 1, f v * v ^ k) = 0) →
    IntegrableOn e (Icc 0 1) →
    (∀ᵐ v ∂volume.restrict (Icc (0 : ℝ) 1), |e v| ≤ |W v|) →
    IntegrableOn (fun v => K v * f v) (Icc 0 1) ∧
    |A (fun v => f v + e v) - readout K f| ≤ r

/-- A linear readout that is exact on noiseless test signals is
controlled by its absolute integral against the error envelope. -/
theorem linear_bound (i : IntegrableOn W (Icc 0 1))
    (j : ∀ g : ℝ → ℝ, IntegrableOn g (Icc 0 1) →
      IntegrableOn (fun v => H v * g v) (Icc 0 1))
    (exactOn : ∀ g : ℝ → ℝ, IntegrableOn g (Icc 0 1) → (∀ v > 1 / 4, g v = 0) →
      (∀ k < n, (∫ v in Icc (0 : ℝ) 1, g v * v ^ k) = 0) →
      IntegrableOn (fun v => K v * g v) (Icc 0 1) ∧ readout H g = readout K g) :
    Accurate K W n (readout H) (radius H W) := by
  intro g e l s z m b
  refine ⟨(exactOn g l s z).1,?_⟩
  rw [← (exactOn g l s z).2]
  simp only [readout,mul_add]
  rw [integral_add (j _ l) (j _ m),add_sub_cancel_left]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae (j _ m).abs (j _ i).abs
  filter_upwards [b] with v hv
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)

/-- The signals f and -f with cancelling errors give the same record,
including at every point outside the physical support. -/
theorem indistinguishable (a : Accurate K W n A r)
    (i : IntegrableOn f (Icc 0 1)) (s : ∀ v > 1 / 4, f v = 0)
    (z : ∀ k < n, (∫ v in Icc (0 : ℝ) 1, f v * v ^ k) = 0)
    (b : ∀ᵐ v ∂volume.restrict (Icc (0 : ℝ) 1), |f v| ≤ |W v|) :
    |readout K f| ≤ r := by
  have p := (a f (-f) i s z i.neg (by simpa only [Pi.neg_apply,abs_neg] using b)).2
  have q := (a (-f) f i.neg (fun v hv => by simp [s v hv]) (fun k hk => by
    simp only [Pi.neg_apply,neg_mul,integral_neg,z k hk,neg_zero]) i b).2
  have c : readout K (-f) = -readout K f := by
    simp only [readout,Pi.neg_apply,mul_neg,integral_neg]
  rw [c] at q
  simp only [Pi.neg_apply,add_neg_cancel,neg_add_cancel,sub_neg_eq_add] at p q
  obtain ⟨p₁,p₂⟩ := abs_le.mp p
  obtain ⟨q₁,q₂⟩ := abs_le.mp q
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- A non-example at zero error. Even on the identically zero signal
a constant answer of one cannot be guaranteed correct. -/
theorem one_fails (K W : ℝ → ℝ) (n : ℕ) :
    ¬ Accurate K W n (fun _ => 1) 0 := by
  intro a
  have h := a (fun _ => 0) (fun _ => 0) (by simp) (by simp) (by simp)
    (by simp) (Eventually.of_forall fun v => by simp)
  norm_num [readout] at h

/-- Certify optimality by a single pair of data-compatible signals.
They force this much error for every algorithm. -/
theorem certificate (a : Accurate K W n (readout H) (radius H W))
    (i : IntegrableOn f (Icc 0 1)) (s : ∀ v > 1 / 4, f v = 0)
    (z : ∀ k < n, (∫ v in Icc (0 : ℝ) 1, f v * v ^ k) = 0)
    (b : ∀ v, |f v| = |W v|) (e : readout K f = radius H W) :
    IsLeast {r | ∃ A, Accurate K W n A r} (radius H W) := by
  refine ⟨⟨_,a⟩,?_⟩
  rintro r ⟨A,h⟩
  rw [← e]
  exact (le_abs_self _).trans (indistinguishable h i s z (Eventually.of_forall fun v => (b v).le))

end Recovery

end Zitter.BubbleChain
