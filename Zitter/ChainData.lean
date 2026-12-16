/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainUpgrade

/-!
# Recovery from a noisy spectrum and one noisy moment

The first n moments (degrees 0 through n-1) are exact, centered
at zero. A separate observation gives the moment of degree n up
to a specified absolute tolerance. The two errors are allowed to
vary independently within their bounds. This is a deterministic
information model, with no assumptions about a probability law.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop
open Polynomial

namespace Recovery

variable {n : ℕ} {K W H f : ℝ → ℝ} {t r c : ℝ}
    {A : (ℝ → ℝ) → ℝ → ℝ}

/-- The additional moment supplied to the algorithm with an error bar. -/
def sample (n : ℕ) (f : ℝ → ℝ) := ∫ v in Icc (0 : ℝ) 1, f v * v ^ n

/-- The extra reading is sample n f up to absolute error t ≥ 0.
The algorithm sees only the corrupted data, in both channels. -/
def WithMoment (K W : ℝ → ℝ) (n : ℕ) (t : ℝ) (A : (ℝ → ℝ) → ℝ → ℝ) (r : ℝ) : Prop :=
  0 ≤ t ∧ ∀ (f e : ℝ → ℝ) (η : ℝ), IntegrableOn f (Icc 0 1) → (∀ v > 1 / 4, f v = 0) →
    (∀ k < n, (∫ v in Icc (0 : ℝ) 1, f v * v ^ k) = 0) →
    IntegrableOn e (Icc 0 1) →
    (∀ᵐ v ∂volume.restrict (Icc (0 : ℝ) 1), |e v| ≤ |W v|) → |η| ≤ t →
    IntegrableOn (fun v => K v * f v) (Icc 0 1) ∧
    |A (fun v => f v + e v) (sample n f + η) - readout K f| ≤ r

theorem ignore_moment {B : (ℝ → ℝ) → ℝ} (a : Accurate K W n B r) (ht : 0 ≤ t) :
    WithMoment K W n t (fun y _ => B y) r :=
  ⟨ht,fun g e _ i s z j b _ => a g e i s z j b⟩

/-- An error in the additional reading can also hide the signal.
No algorithm can distinguish this pair, even using a nonlinear rule. -/
theorem data_lower (a : WithMoment K W n t A r)
    (i : IntegrableOn f (Icc 0 1)) (s : ∀ v > 1 / 4, f v = 0)
    (z : ∀ k < n, (∫ v in Icc (0 : ℝ) 1, f v * v ^ k) = 0)
    (b : ∀ v, |f v| = |W v|) (m : |sample n f| ≤ t) :
    |readout K f| ≤ r := by
  have l := Eventually.of_forall (f := ae (volume.restrict (Icc (0 : ℝ) 1)))
    (fun v => (b v).le)
  have p := (a.2 f (-f) (-(sample n f)) i s z i.neg
    (by simpa only [Pi.neg_apply,abs_neg] using l) (by rwa [abs_neg])).2
  have q := (a.2 (-f) f (sample n f) i.neg (fun v hv => by simp [s v hv]) (fun k hk => by
    simp only [Pi.neg_apply,neg_mul,integral_neg,z k hk,neg_zero]) i l m).2
  have y : sample n (-f) = -sample n f := by
    simp only [sample,Pi.neg_apply,neg_mul,integral_neg]
  have x : readout K (-f) = -readout K f := by
    simp only [readout,Pi.neg_apply,mul_neg,integral_neg]
  rw [x,y] at q
  simp only [Pi.neg_apply,add_neg_cancel,neg_add_cancel,sub_neg_eq_add] at p q
  obtain ⟨p₁,p₂⟩ := abs_le.mp p
  obtain ⟨q₁,q₂⟩ := abs_le.mp q
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem ignore_optimal (a : Accurate K W n (readout H) (radius H W))
    (i : IntegrableOn f (Icc 0 1)) (s : ∀ v > 1 / 4, f v = 0)
    (z : ∀ k < n, (∫ v in Icc (0 : ℝ) 1, f v * v ^ k) = 0)
    (b : ∀ v, |f v| = |W v|) (e : readout K f = radius H W)
    (m : |sample n f| ≤ t) :
    IsLeast {u | ∃ B, WithMoment K W n t B u} (radius H W) := by
  refine ⟨⟨_,ignore_moment a ((abs_nonneg _).trans m)⟩,?_⟩
  rintro u ⟨B,l⟩
  exact e ▸ (le_abs_self _).trans (data_lower l i s z b m)

/-- A linear correction using the extra sample, including the full
price of propagating its independent error through the coefficient c. -/
theorem data_upper (i : IntegrableOn W (Icc 0 1)) (ht : 0 ≤ t)
    (j : ∀ g : ℝ → ℝ, IntegrableOn g (Icc 0 1) →
      IntegrableOn (fun v => H v * g v) (Icc 0 1))
    (exactOn : ∀ g : ℝ → ℝ, IntegrableOn g (Icc 0 1) → (∀ v > 1 / 4, g v = 0) →
      (∀ k < n, (∫ v in Icc (0 : ℝ) 1, g v * v ^ k) = 0) →
      IntegrableOn (fun v => K v * g v) (Icc 0 1) ∧
        readout H g + c * sample n g = readout K g) :
    WithMoment K W n t (fun y a => readout H y + c * a) (radius H W + |c| * t) := by
  refine ⟨ht,?_⟩
  intro g e η l s z m b y
  obtain ⟨u,v⟩ := exactOn g l s z
  have a : readout H (fun v => g v + e v) = readout H g + readout H e := by
    simp only [readout,mul_add]
    exact integral_add (j _ l) (j _ m)
  have err : |readout H e| ≤ radius H W := by
    refine abs_integral_le_integral_abs.trans (integral_mono_ae (j _ m).abs (j _ i).abs ?_)
    filter_upwards [b] with v hv
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
  refine ⟨u,?_⟩
  dsimp only
  rw [a,← v,show readout H g + readout H e + c * (sample n g + η) -
    (readout H g + c * sample n g) = readout H e + c * η by ring]
  refine (abs_add_le _ _).trans (add_le_add err ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left y (abs_nonneg _)

/-- A nominally exact reading still cannot rescue the constant-one
algorithm at zero signal. A negative error bar is ruled out explicitly. -/
theorem data_failures (K W : ℝ → ℝ) (n : ℕ) :
    (¬ WithMoment K W n 0 (fun _ _ => 1) 0) ∧
    (∀ B R, ¬ WithMoment K W n (-1) B R) := by
  refine ⟨fun a => ?_,fun _ _ b => (by norm_num : ¬ (0 : ℝ) ≤ -1) b.1⟩
  have h := a.2 (fun _ => 0) (fun _ => 0) 0 (by simp) (by simp) (by simp)
    (by simp) (Eventually.of_forall fun v => by simp) (by simp)
  norm_num [readout] at h

end Recovery

end Zitter.BubbleChain
