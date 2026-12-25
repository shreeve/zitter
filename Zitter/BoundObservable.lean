/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundRigidity

/-!
# Energy, magnetism and size at equal binding
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m E a b r : ℝ} {V P Q : ℝ → ℝ}

/-- Mean electron radius in the three-dimensional probability measure, after
the radial volume factor has been absorbed in the two components. -/
def meanRadius (P Q : ℝ → ℝ) : ℝ :=
  (∫ r in Ioi (0 : ℝ), r * density P Q r) / weight P Q

/-- A pointwise inequality whose equality test is independent of radius retains
that exact equality test after integration. -/
theorem compare_integrals {f g : ℝ → ℝ} {T : Prop}
    (fi : IntegrableOn f (Ioi 0)) (gi : IntegrableOn g (Ioi 0))
    (e : ∀ r, 0 < r → f r ≤ g r ∧ (f r = g r ↔ T)) :
    (∫ r in Ioi (0 : ℝ), f r) ≤ (∫ r in Ioi (0 : ℝ), g r) ∧
    ((∫ r in Ioi (0 : ℝ), f r) = (∫ r in Ioi (0 : ℝ), g r) ↔ T) := by
  refine ⟨setIntegral_mono_on fi gi measurableSet_Ioi (fun r hr => (e r hr).1), ?_⟩
  refine ⟨fun h => ?_, fun t => setIntegral_congr_fun measurableSet_Ioi
    (fun r hr => (e r hr).2.mpr t)⟩
  by_contra hn
  have hs : 0 < ∫ r in Ioi (0 : ℝ), g r - f r := by
    have l : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun r => g r - f r := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact sub_nonneg.mpr (e r hr).1
    apply (integral_pos_iff_support_of_nonneg_ae l (gi.integrable.sub fi.integrable)).mpr
    refine lt_of_lt_of_le ?_ (measure_mono (s := Ioi (0 : ℝ)) ?_)
    · rw [Measure.restrict_apply measurableSet_Ioi, inter_self]
      exact isOpen_Ioi.measure_pos _ nonempty_Ioi
    · exact fun r hr => sub_ne_zero.mpr (Ne.symm (mt (e r hr).2.mp hn))
  rw [integral_sub gi fi, h, sub_self] at hs
  exact (lt_irrefl 0) hs

/-- An electron with the same energy as a point-Coulomb ground state is at least
as magnetic. Equality uniquely identifies that field in this source class. -/
theorem Radial.magnetism_minimal (h : Radial m (m * root a) V P Q) (d : Regular P Q)
    (l : Localized P Q) (v : Source V) (p : ∀ s, 0 < s → 0 < P s)
    (hm : 0 < m) (ha : 0 < a) (hu : a < 1) :
    diracG a ≤ response m P Q ∧
    (diracG a = response m P Q ↔ EqOn V (point a) (Ioi 0)) := by
  have t := compare_integrals (T := EqOn V (point a) (Ioi 0))
    (f := fun r => root a * density P Q r) (l.norm.integrable.const_mul _)
    (h.balance_int l) (fun r hr => by
      have w := h.shell_bounds d v p hm ha hu hr
      exact ⟨w.2.2.1, w.2.2.2.2.trans (h.ratio_at_iff d v p hm ha hu hr)⟩)
  rw [integral_const_mul, ← weight] at t
  have hw := h.weight_pos d l
  have lt : root a ≤ betaMean P Q := (le_div_iff₀ hw).mpr t.1
  have eq : root a = betaMean P Q ↔ EqOn V (point a) (Ioi 0) := by
    rw [betaMean, eq_div_iff hw.ne']
    exact t.2
  rw [diracG, h.magnetic_identity d l, ← eq]
  exact ⟨by linarith, ⟨fun _ => by linarith, fun _ => by linarith⟩⟩

theorem Radial.size_bound (h : Radial m (m * root a) V P Q) (d : Regular P Q)
    (l : Localized P Q) (v : Source V) (p : ∀ s, 0 < s → 0 < P s)
    (hm : 0 < m) (ha : 0 < a) (hu : a < 1) :
    response m P Q ≤ (4 * m * a / 3) * meanRadius P Q ∧
    (response m P Q = (4 * m * a / 3) * meanRadius P Q ↔ EqOn V (point a) (Ioi 0)) := by
  have t := compare_integrals (T := EqOn V (point a) (Ioi 0))
    (f := fun r => 2 * moment P Q r) (g := fun r => a * (r * density P Q r))
    ((h.moment_int l).integrable.const_mul 2) (l.first.integrable.const_mul a) (fun r hr => by
      have q := h.ratio_bound d v p hm ha hu hr
      have w := component_bounds ha hu (p r hr) q.1 q.2
      have e := w.2.2.2.1.trans (h.ratio_at_iff d v p hm ha hu hr)
      rw [show 2 * moment P Q r = r * (2 * P r * Q r) by unfold moment; ring,
        mul_left_comm a r, mul_le_mul_iff_right₀ hr, mul_right_inj' hr.ne']
      exact ⟨w.2.1, e⟩)
  rw [integral_const_mul, integral_const_mul] at t
  have hw := h.weight_pos d l
  rw [response, meanRadius, ← t.2]
  constructor
  · field_simp
    linarith [t.1]
  · constructor <;> intro e <;> field_simp at * <;> linarith

/-- Two sharp inequalities for directly defined quantities. E includes rest energy.
Both endpoints are attained only for the potential with coupling fixed by E/m. -/
theorem energy_magnetism_size (h : Eigen m E V (spinor P Q spinUp)) (d : Regular P Q)
    (l : Localized P Q) (v : Source V) (p : ∀ s, 0 < s → 0 < P s)
    (hE : 0 < E) (he : E < m) (hb : b ≠ 0) :
    (2 / 3) * (1 + 2 * (E / m)) ≤ readout m b V P Q ∧
    readout m b V P Q ≤ (4 * m * matched m E / 3) * meanRadius P Q ∧
    ((2 / 3) * (1 + 2 * (E / m)) = readout m b V P Q ↔
      EqOn V (point (matched m E)) (Ioi 0)) ∧
    (readout m b V P Q = (4 * m * matched m E / 3) * meanRadius P Q ↔
      EqOn V (point (matched m E)) (Ioi 0)) := by
  obtain ⟨ha, hu, e⟩ := matched_spec hE he
  have hm := hE.trans he
  have eq : E / m = root (matched m E) := by
    rw [div_eq_iff hm.ne', mul_comm]
    exact e
  have g := h.radial
  rw [g.readout_eq d l hm hb, eq]
  rw [e] at g
  have t := g.magnetism_minimal d l v p hm ha hu
  have u := g.size_bound d l v p hm ha hu
  exact ⟨t.1, u.1, t.2, u.2⟩

end Zitter.BoundElectron
