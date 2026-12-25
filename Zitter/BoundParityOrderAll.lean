/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundParityShield

/-!
# The opposite-parity ordering and its exact point-charge control
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]


theorem screen_order (h : μ {0} = 0) (p : 0 < μ.real univ) (l : μ.real univ < z)
    (u : z < 1) (hk : 1 ≤ k) (n : ℕ) :
    energyAt (-k) (shield z μ) (n + 1) < energyAt k (shield z μ) n := by
  have v := cloud_field h l u
  obtain ⟨F,f⟩ := v.mode (.inr hk) n
  obtain ⟨G,g⟩ := v.mode (.inl (neg_le_neg hk)) (n + 1)
  have i := shield_order v.toElectric (fun _ _ _ _ w => sub_le_sub_left (inside_mono μ w) z)
    (one_pos.trans_le hk) f g
  obtain ⟨r,s,hr,j,t⟩ := inside_cloud h p
  exact i.1.lt_of_ne (fun a => (sub_lt_sub_left t z).not_ge (i.2 a.symm r s hr j))

theorem point_field (p : 0 < z) (u : z < 1) : Ion z (point z) (fun _ => z) := by
  simpa [shield_zero,inside] using cloud_field (μ := 0) (by simp) (by simpa using p) u

theorem point_order (p : 0 < z) (u : z < 1) (hk : 1 ≤ k) (n : ℕ) :
    energyAt k (point z) n = energyAt (-k) (point z) (n + 1) := by
  have v := point_field p u
  obtain ⟨F,f⟩ := v.mode (.inr hk) n
  obtain ⟨G,g⟩ := v.mode (.inl (neg_le_neg hk)) (n + 1)
  have a := one_pos.trans_le hk
  exact le_antisymm
    (charge_order v.toElectric (source_point p) (point_concave _) (fun _ _ _ _ _ => le_rfl) a f g).1
    (shield_order v.toElectric (fun _ _ _ _ _ => le_rfl) a f g).1

/-- The exterior Coulomb charge can be identical in the three cases.
Every shell radius, every angular channel and every radial label suffice. -/
theorem parity_examples (p : 0 < z) (l : z < u) (t : u < 1)
    {R : ℝ≥0} (r : 0 < R) (hk : 1 ≤ k) (n : ℕ) :
    let V := shells (singleShell z R)
    let W := shield u (singleShell (u - z) R)
    energyAt k V n < energyAt (-k) V (n + 1) ∧
    energyAt k (point z) n = energyAt (-k) (point z) (n + 1) ∧
    energyAt (-k) W (n + 1) < energyAt k W n := by
  have i := single_total p.le R
  have j := single_total (sub_nonneg.mpr l.le) R
  have a := l.trans t
  exact ⟨extended_order (by rwa [i]) (by rwa [i])
    (by
      intro h
      have y := single_off_center r z
      rw [h,i] at y
      simp [singleShell,p.not_ge] at y) hk n,point_order p a hk n,
    screen_order (single_off_center r _) (by rw [j]; exact sub_pos.mpr l)
      (by rw [j]; linarith only [p]) t hk n⟩

end Zitter.BoundElectron.Parity
