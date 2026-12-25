/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCircular

/-!
# A Coulomb state with a nodeless large component and a nodal small component
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k m z E e u v g b c s t r : ℝ} {V P Q A D : ℝ → ℝ}

def dUpper (g v b r : ℝ) := coulombFactor g v r * (r + b)

def dSmall (g v s c r : ℝ) := coulombFactor g v r * (s * r - c)

theorem nodal_channel (hk : 1 ≤ k) (z g v b c s e : ℝ)
    (a : (g + k) * b = z * c) (d : (k - g) * c = z * b)
    (j : v = (1 + e) * s) (l : v * s = 1 - e)
    (f : g + (k + 1) - v * b = (1 + e) * c - z * s)
    (h : (g + 1 - k) * s + v * c = (e - 1) * b + z) :
    Channel k 1 e (point z) (dUpper g v b) (dSmall g v s c) := by
  refine ⟨Or.inr hk, ?_, ?_⟩
  · intro r hr
    refine ((coulombFactor_slope g v hr).mul ((hasDerivAt_id' r).add_const b)).congr_deriv ?_
    unfold dUpper dSmall point
    field_simp
    linear_combination coulombFactor g v r * a - r ^ 2 * coulombFactor g v r * j +
      r * coulombFactor g v r * f
  intro r hr
  refine ((coulombFactor_slope g v hr).mul
    (((hasDerivAt_id' r).const_mul s).sub_const c)).congr_deriv ?_
  unfold dUpper dSmall point
  field_simp
  linear_combination coulombFactor g v r * d - r ^ 2 * coulombFactor g v r * l +
    r * coulombFactor g v r * h

theorem d_decay (hg : 0 < g) (hv : 0 < v) :
    Tendsto (fun r => coulombFactor g v r * r) atTop (𝓝 0) := by
  refine (coulombFactor_limits (add_pos hg one_pos) hv).2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [coulombFactor, coulombFactor, Real.rpow_add_one hr.ne']
  ring

theorem nodal_regular (hg : 0 < g) (hv : 0 < v) (hb : 0 < b) (s c : ℝ) :
    Regular (dUpper g v b) (dSmall g v s c) ∧
      ∀ x, 0 < x → 0 < dUpper g v b x := by
  have p (r : ℝ) (hr : 0 < r) : 0 < dUpper g v b r :=
    mul_pos (coulombFactor_pos g v hr) (add_pos hr hb)
  obtain ⟨l, r⟩ := coulombFactor_limits hg hv
  have z := d_decay hg hv
  have a : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine ⟨⟨?_, ?_, ?_, ?_, 1, one_pos, Or.inl (p 1 one_pos).ne'⟩, p⟩
  · simpa only [dUpper, zero_mul] using! l.mul (a.add_const b)
  · simpa only [dSmall, zero_mul] using! l.mul ((a.const_mul s).sub_const c)
  · have i := z.add (r.mul_const b)
    rw [zero_mul, zero_add] at i
    refine i.congr' ?_
    filter_upwards with x
    simp only [dUpper, mul_add]
  · have i := (z.const_mul s).sub (r.mul_const c)
    rw [mul_zero, zero_mul, sub_zero] at i
    refine i.congr' ?_
    filter_upwards with x
    dsimp only [Pi.sub_apply, dSmall]
    ring

theorem d_regular (hg : 1 < g) (hv : 0 < v) (hb : 0 < b) (s c : ℝ) :
    Regular (dUpper g v b) (dSmall g v s c) ∧
      (∀ x, 0 < x → 0 < dUpper g v b x) ∧
      Tendsto (fun x => dUpper g v b x ^ 2 / x) (𝓝[>] 0) (𝓝 0) := by
  have j := zero_lt_one.trans hg
  have i := nodal_regular j hv hb s c
  refine ⟨i.1, i.2, ?_⟩
  have l := (coulombFactor_limits j hv).1
  have a : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have y := (coulombFactor_limits (sub_pos.mpr hg) hv).1
  have t := (l.mul y).mul ((a.add_const b).pow 2)
  rw [zero_mul, zero_mul] at t
  refine t.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  dsimp only [Pi.mul_apply, Pi.pow_apply, dUpper, coulombFactor]
  rw [Real.rpow_sub_one (mem_Ioi.mp hx).ne']
  ring

end Zitter.BoundElectron
