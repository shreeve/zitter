/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFermiCalibrate
import Zitter.BoundSnBallScale

/-!
# Distinct Fermi shapes are comparable by enclosed charge
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m n a b c d z u v x y r s t E B : ℝ}

theorem sharp_shape (hz : 0 < z) (hs : 0 < s) :
    dilate (fermiShape z 0) s = filled z s := by
  rw [fermiShape, ite_eq_left rfl, dilate_filled hz one_pos hs, mul_one]

theorem soft_shape (hz : 0 < z) (ht : 0 < t) (hs : 0 < s) :
    dilate (fermiShape z t) s = fermiSource z (s * t) (s * (1 - t)) := by
  rw [fermiShape, ite_eq_right ht.ne', dilate_fermi hz ht _ hs]

theorem soft_sharp (hz : 0 < z) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v) :
    let A := dilate (fermiShape z t) u
    let D := dilate (fermiShape z 0) v
    A ≠ D ∧ Crosses A D := by
  dsimp only
  rw [sharp_shape hz hv, soft_shape hz ht hu]
  refine ⟨fermi_not_ball hz (mul_pos hu ht) _ hv, ?_⟩
  have h := (fermi_central hz (mul_pos hu ht) (u * (1 - t))).crosses hv
  rwa [fermi_total hz (mul_pos hu ht)] at h

theorem shape_compare (hz : 0 < z) (hx : 0 ≤ x) (i : x < y) (hu : 0 < u) (hv : 0 < v) :
    let A := dilate (fermiShape z y) u
    let D := dilate (fermiShape z x) v
    A ≠ D ∧ (Crosses A D ∨ Crosses D A) := by
  have hy := hx.trans_lt i
  rcases hx.eq_or_lt with h|h
  · subst x
    have t := soft_sharp hz hy hu hv
    exact ⟨t.1, Or.inl t.2⟩
  dsimp only
  rw [soft_shape hz hy hu, soft_shape hz h hv]
  have w := mul_pos hu hy
  have j := mul_pos hv h
  refine ⟨fun e => ?_, (le_total (v * x) (u * y)).imp
    (fun l => fermi_crosses hz j l _ _) (fun l => fermi_crosses hz w l _ _)⟩
  obtain ⟨a, b⟩ := (fermi_unique hz w j).mp e
  have q : u = v := by linarith only [a, b]
  rw [q] at a
  exact i.ne (mul_left_cancel₀ hv.ne' a.symm)

theorem shape_cover (hz : 0 < z) (ha : 0 < a) (hc : 0 < c) :
    let t := a / (a + c)
    t ∈ Ioo (0 : ℝ) 1 ∧ dilate (fermiShape z t) (a + c) = fermiSource z a c := by
  have p : 0 < a + c := by positivity
  have h := div_pos ha p
  refine ⟨⟨h, (div_lt_one p).mpr (lt_add_of_pos_right a hc)⟩, ?_⟩
  rw [soft_shape hz h p, mul_sub, mul_one, mul_div_cancel₀ _ p.ne', add_sub_cancel_left]

end Zitter.BoundElectron
