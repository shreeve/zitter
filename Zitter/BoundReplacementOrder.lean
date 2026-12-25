/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundReplacements

/-!
# Opposite signs of the magnetic variation at fixed energy
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z B E G u v t : ℝ} {μ ν ω : Measure ℝ≥0}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ω]

variable {H S : ℝ≥0} {w : ℝ}

theorem replacement_order (hm : 0 < m) (hB : B ≠ 0) (hz : 0 < (ω + μ).real univ)
    (hu : (ω + μ).real univ < 1) (h : ν.real univ = μ.real univ)
    (i : (orbital (ω + μ) m).E = (orbital (ω + ν) m).E)
    (n : μ ≠ ν) (v : ∀ x y : ℝ, 0 < x → x ≤ y → shells ν x < shells μ x →
      shells ν y ≤ shells μ y) :
    magneticG (ω + μ) B m < magneticG (ω + ν) B m := by
  have q := replace_total (ω := ω) h
  have k := spherical_magnetic_compare (ω + μ) (ω + ν) hm hB hz hu (by rwa [q]) (by rwa [q])
    (fun x y hx xy a => by
      rw [i, sub_self, zero_add, sub_neg, add_field _ _ hx, add_field _ _ hx,
        add_lt_add_iff_left] at a
      have hy := hx.trans_le xy
      rw [i, sub_self, zero_add, sub_nonpos, add_field _ _ hy, add_field _ _ hy,
        add_le_add_iff_left]
      exact v _ _ hx xy a)
  exact k.1.lt_of_ne (fun e => n (cancel_background (k.2.mp e)))

theorem shell_replacement (hm : 0 < m) (hB : B ≠ 0) (hz : 0 < (ω + μ).real univ)
    (hu : (ω + μ).real univ < 1) (h : μ ≠ singleShell (μ.real univ) S)
    (e : (orbital (ω + singleShell (μ.real univ) S) m).E = (orbital (ω + μ) m).E) :
    magneticG (ω + μ) B m < magneticG (ω + singleShell (μ.real univ) S) B m := by
  refine replacement_order hm hB hz hu (single_total measureReal_nonneg S) e.symm h ?_
  intro x y hx xy a
  have hy := hx.trans_le xy
  rcases le_total (S : ℝ) y with j|j
  · rw [shells, single_eval measureReal_nonneg, max_eq_left j, ← div_eq_mul_inv, ← neg_div]
    exact (shells_above_point μ y hy).1
  rw [shells, single_eval measureReal_nonneg, max_eq_right (xy.trans j)] at a
  rw [shells, single_eval measureReal_nonneg, max_eq_right j]
  exact a.le.trans ((spherical_source μ).1.potential hx hy xy)

theorem split_replacement (hm : 0 < m) (hB : B ≠ 0) (hz : 0 < (ω + μ).real univ)
    (hu : (ω + μ).real univ < 1) (v : 0 < (H : ℝ)) (u : ∀ᵐ R ∂μ, R < H)
    (i : w ∈ Ioc 0 (μ.real univ))
    (e : (orbital (ω + endpoints (μ.real univ) w H) m).E = (orbital (ω + μ) m).E) :
    magneticG (ω + endpoints (μ.real univ) w H) B m < magneticG (ω + μ) B m := by
  have p := i.1.le
  have q := i.2
  have a := endpoints_total p q H
  have t := replace_total (ω := ω) a
  have n : endpoints (μ.real univ) w H ≠ μ := by
    intro g
    have j : μ {H} = 0 := measure_mono_null (t := {r | ¬ r < H})
      (by intro x hx; rw [mem_singleton_iff.mp hx]; exact lt_irrefl _) (ae_iff.mp u)
    rw [← g] at j
    have y : (μ.real univ ≤ w ∨ ¬ 0 = H) ∧ w ≤ 0 := by simpa [endpoints, singleShell] using j
    exact i.1.not_ge y.2
  refine replacement_order hm hB (by rwa [t]) (by rwa [t]) a.symm e n ?_
  intro x y hx xy b
  have hy := hx.trans_le xy
  have s := u.mono (fun _ h => h.le)
  rcases le_total (H : ℝ) y with d|d
  · rw [shells_outside μ s d, endpoints_outside p q hy d]
  have l := (endpoints_inside (V := shells μ) p q hx (xy.trans d) 0).mp
    (by rw [zero_add]; exact sub_neg.mpr b)
  have c : (μ.real univ - w) + (0 + w * (H : ℝ)⁻¹) * H ≤ effective (shells μ) H := by
    rw [effective, shells_outside μ s (H := H) le_rfl, point]
    field_simp
    linarith
  have j := affine_bridge (spherical_source μ).2 hx xy d l.le c
  by_contra! k
  rw [endpoints_potential p q H hy, max_eq_right d] at k
  rw [effective] at j
  field_simp at k j
  linarith only [k, j]

end Zitter.BoundElectron
