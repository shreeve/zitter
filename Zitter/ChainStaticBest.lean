/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainStatic

/-!
# The smallest possible absolute integral of a magnetic chain

Optimize directly over every static kernel preserving the reference
on supported inputs with the same vanishing moments. No polynomial
or momentum-by-momentum representation is imposed on competitors.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Static
open Polynomial


variable {K g : ℝ → ℝ} {p : ℝ[X]} {n : ℕ} {α : ℝ}

/-- Universal validity for the complete magnetic integral. -/
def Preserves (K : ℝ → ℝ) (n : ℕ) : Prop :=
  ∀ g : ℝ → ℝ, IntegrableOn g (Icc 0 1) → (∀ v > 1 / 4, g v = 0) →
    (∀ k < n, (∫ v in Icc (0 : ℝ) 1, g v * v ^ k) = 0) →
    IntegrableOn (fun v => K v * g v) (Icc 0 1) ∧
    (∫ v in Icc (0 : ℝ) 1, K v * g v) = ∫ v in Icc (0 : ℝ) 1, kernel 1 v * g v

theorem preserves (h : ∀ z ≤ 0, 0 < p.eval z) (d : p.natDegree ≤ n) :
    Preserves (kernel p) n := by
  intro g i _ m
  exact ⟨(integrate h d i m).1,(integrate h d i m).2.trans (plain i).2.symm⟩

theorem original (n : ℕ) : Preserves (kernel 1) n := preserves (by simp) (by simp)

variable (S : Species)

/-- Value of the reweighted static integral in physical units. -/
theorem value (α : ℝ) (h : Preserves K n) :
    IntegrableOn (fun v => K v * spectrum S α (n+1) v) (Icc 0 1) ∧
    α / π * (∫ v in Icc (0 : ℝ) 1, K v * spectrum S α (n+1) v) =
      contribution S α (n+1) := by
  obtain ⟨i,e⟩ := h _ (spectral_int S α (n+1))
    (fun _ hv => spectral_support _ _ _ hv.le) (signed_moments S α n).1
  exact ⟨i,by rw [e,magnetic]⟩

/-- An incompatible kernel. The zero moments alone would not
reject it unless the target was proved nonzero. -/
theorem zero_fails (n : ℕ) : ¬ Preserves (fun _ => 0) n := by
  intro h
  have eq := (value electron 1 h).2
  have a := contribution_pos electron one_pos (n+1)
  rw [← eq] at a
  simp at a

theorem spectrum_nonzero (hα : 0 < α) (n : ℕ) :
    ¬ spectrum S α (n+1) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 := by
  intro e
  have a := pow_pos (response_pos S hα one_pos) (n+1)
  rw [chain_dispersion S α (Nat.succ_pos n) one_pos] at a
  apply a.ne'
  refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (by simp)
  filter_upwards [e] with v hv
  simp [hv]

/-- A second input density with the same absolute value and the
same zero moments lower-bounds the cost of every competitor. -/
theorem lower (i : IntegrableOn g (Icc 0 1)) (s : ∀ v > 1 / 4, g v = 0)
    (z : ∀ k < n, (∫ v in Icc (0 : ℝ) 1, Cut.dual p g v * v ^ k) = 0)
    (h : Preserves K n) :
    (∫ v in Icc (0 : ℝ) 1, kernel 1 v * Cut.dual p g v) ≤
      variation (fun v => K v * g v) := by
  have d (v : ℝ) (hv : 1/4 < v) : Cut.dual p g v = 0 := by simp [Cut.dual,s v hv]
  obtain ⟨_,e⟩ := h _ (Cut.dual_int p i) d z
  rw [← e]
  refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans_eq ?_)
  apply integral_congr_ae
  filter_upwards with v
  rw [abs_mul,Cut.abs_dual,abs_mul]

private theorem sharp (h : ∀ z ≤ 0, 0 < p.eval z) (d : p.natDegree ≤ n)
    (i : IntegrableOn g (Icc 0 1)) (s : ∀ v > 1 / 4, g v = 0)
    (z : ∀ k < n, (∫ v in Icc (0 : ℝ) 1, Cut.dual p g v * v ^ k) = 0) :
    variation (fun v => kernel p v * g v) =
      ∫ v in Icc (0 : ℝ) 1, kernel 1 v * Cut.dual p g v := by
  have w (v : ℝ) (hv : 1/4 < v) : Cut.dual p g v = 0 := by simp [Cut.dual,s v hv]
  rw [← (preserves h d _ (Cut.dual_int p i) w z).2]
  apply integral_congr_ae
  filter_upwards [Cut.interior_ae] with v hv
  have e := sign h hv.1.le 1
  simp only [mul_one] at e
  rw [abs_mul,Cut.dual]
  split
  next a => rw [abs_of_nonneg (e.mpr a)]
  next a => rw [abs_of_neg (lt_of_not_ge (mt e.mp a)),neg_mul,mul_neg]

/-- A lower bound using any test density with smaller absolute value,
support in the pair interval and the same vanishing moments. -/
theorem dual_bound {f : ℝ → ℝ} (i : IntegrableOn f (Icc 0 1))
    (supp : ∀ v > 1 / 4, f v = 0)
    (z : ∀ k < n, (∫ v in Icc (0 : ℝ) 1, f v * v ^ k) = 0)
    (b : ∀ᵐ v ∂volume.restrict (Icc (0 : ℝ) 1), |f v| ≤ |g v|)
    (h : Preserves K n) (j : IntegrableOn (fun v => K v * g v) (Icc 0 1)) :
    (∫ v in Icc (0 : ℝ) 1, kernel 1 v * f v) ≤
      variation (fun v => K v * g v) := by
  obtain ⟨a,e⟩ := h _ i supp z
  rw [← e]
  apply integral_mono_ae a j.abs
  filter_upwards [b] with v hv
  exact (le_abs_self _).trans (by
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left hv (abs_nonneg _))

private theorem normalized {x : ℝ} (d : p.natDegree ≤ n)
    (e : ∀ z ≤ 0, 0 < p.eval z) (hx : 0 < x) :
    Cut.ExactWeight (fun v => p.eval v / p.eval (-1 / x)) n x := by
  have k := e (-1 / x) (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  refine (Cut.exact_iff hx).mpr ⟨C (p.eval (-1 / x))⁻¹ * p,
    (natDegree_C_mul_le ..).trans d,?_,?_⟩
  · rw [eval_mul,eval_C,inv_mul_cancel₀ k.ne']
  filter_upwards with v
  rw [eval_mul,eval_C,div_eq_inv_mul]

private theorem best_point {x : ℝ} {w : ℝ → ℝ}
    (i : IntegrableOn g (Icc 0 1)) (s : ∀ v > 1 / 4, g v = 0)
    (d : p.natDegree ≤ n) (e : ∀ z ≤ 0, 0 < p.eval z)
    (u : ∀ k < n, (∫ v in Icc (0 : ℝ) 1, Cut.dual p g v * v ^ k) = 0)
    (hx : 0 < x) (h : Cut.ExactWeight w n x) :
    variation (fun v => p.eval v / p.eval (-1 / x) * (g v / (v + 1/x))) ≤
    variation (fun v => w v * (g v / (v + 1/x))) := by
  have q (v : ℝ) (hv : 1/4 < v) : Cut.dual p g v = 0 := by simp [Cut.dual,s v hv]
  have k := e (-1 / x) (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  have l := normalized d e hx
  have a := (l.2 _ (Cut.dual_int p i) q u).2
  have c := (h.2 _ (Cut.dual_int p i) q u).2
  refine le_trans (b := ∫ v in Icc (0 : ℝ) 1, Cut.dual p g v / (v + 1/x)) ?_ ?_
  · rw [← a]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [Cut.interior_ae] with v hv
    have t := hv.1
    simp only [abs_mul,abs_div,abs_of_pos k,abs_of_pos (by positivity : 0 < v + 1/x),
      Cut.dual]
    split
    next b => rw [abs_of_nonneg b]
    next b => rw [abs_of_neg (lt_of_not_ge b)]; ring
  rw [← c]
  refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans_eq ?_)
  apply integral_congr_ae
  filter_upwards with v
  rw [abs_mul,abs_div,Cut.abs_dual,abs_mul,abs_div]

/-- A proposed polynomial can be certified without comparison to any
other candidate. Its n signed moment equations suffice. -/
theorem certify (d : p.natDegree ≤ n) (b : ∀ z ≤ 0, 0 < p.eval z)
    (z : ∀ k < n, (∫ v in Icc (0 : ℝ) 1, Cut.dual p (spectrum S α (n + 1)) v * v ^ k) = 0) :
    let g := spectrum S α (n+1)
    Preserves (kernel p) n ∧
      (∀ K, Preserves K n →
        variation (fun v => kernel p v * g v) ≤ variation (fun v => K v * g v)) ∧
      ∀ x > 0, Cut.ExactWeight (fun v => p.eval v / p.eval (-1 / x)) n x ∧
        ∀ w, Cut.ExactWeight w n x →
          weighted S α n x (fun v => p.eval v / p.eval (-1 / x)) ≤ weighted S α n x w := by
  have i := spectral_int S α (n+1)
  have s (v : ℝ) (hv : 1/4 < v) := spectral_support S α (n+1) hv.le
  exact ⟨preserves b d,fun _ h => (sharp b d i s z).trans_le (lower i s z h),
    fun _ hx => ⟨normalized d b hx,fun _ h =>
      div_le_div_of_nonneg_right (best_point i s d b z hx h) (abs_nonneg _)⟩⟩

/-- One common optimizer, including the ability to check a proposed
polynomial by verifying its n signed moment conditions. -/
theorem simultaneous (hα : 0 < α) (n : ℕ) :
    let g := spectrum S α (n+1)
    ∃ p : ℝ[X], p.degree = n ∧ (∀ z ≤ 0, 0 < p.eval z) ∧
      (∀ k < n, (∫ v in Icc (0 : ℝ) 1, Cut.dual p g v * v ^ k) = 0) ∧
      Preserves (kernel p) n ∧
      (∀ K, Preserves K n →
        variation (fun v => kernel p v * g v) ≤ variation (fun v => K v * g v)) ∧
      ∀ x > 0, Cut.ExactWeight (fun v => p.eval v / p.eval (-1 / x)) n x ∧
        ∀ w, Cut.ExactWeight w n x →
          weighted S α n x (fun v => p.eval v / p.eval (-1 / x)) ≤ weighted S α n x w := by
  obtain ⟨q,d,b,z⟩ := Cut.exterior (spectral_int S α _) (spectrum_nonzero S hα n) n
  exact ⟨q,d,b,z,certify S (natDegree_le_of_degree_le d.le) b z⟩

/-- The infimum over all admissible static kernels is attained.
A polynomial chosen without using x supplies an exact optimizer. -/
theorem static_best (hα : 0 < α) (n : ℕ) :
    ∃ p : ℝ[X], p.degree = n ∧ (∀ z ≤ 0, 0 < p.eval z) ∧
      Preserves (kernel p) n ∧ ∀ K, Preserves K n →
        variation (fun v => kernel p v * spectrum S α (n+1) v) ≤
        variation (fun v => K v * spectrum S α (n+1) v) := by
  obtain ⟨q,d,b,_,h,a,_⟩ := simultaneous S hα n
  exact ⟨q,d,b,h,a⟩

end Static

end Zitter.BubbleChain
