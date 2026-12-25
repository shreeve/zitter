/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundLift

/-!
# Existence of the lowest Cartesian state for every positive spherical charge
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal
open CorrelationCircle SelfField

/-- A representative of a stationary doublet, with real radial functions. -/
structure Orbital where
  E : ℝ
  P : ℝ → ℝ
  Q : ℝ → ℝ
  deriving Inhabited

variable {m z : ℝ} {V : ℝ → ℝ} {a : Orbital}

/-- Certification for an orbital with fixed phase and amplitude at one.
The shell construction below proves every field, including localization. -/
structure Fits (m z : ℝ) (V : ℝ → ℝ) (a : Orbital) : Prop where
  mass : 0 < m
  charge : 0 < z
  subcritical : z < 1
  bounds : ∀ r, 0 < r → point z r ≤ V r ∧ V r ≤ 0
  source : Source V
  concave : ConcaveOn ℝ (Ioi 0) (effective V)
  floor : m * root z ≤ a.E
  bound : a.E < m
  radial : Radial m a.E V a.P a.Q
  regular : Regular a.P a.Q
  scale : a.P 1 = 1
  pos : ∀ r, 0 < r → 0 < a.P r
  lower : ∀ r, 0 < r → 0 ≤ a.Q r ∧ a.Q r ≤ ratio z * a.P r

theorem no_threshold (h : a.E = m) : ¬ Fits m z V a := fun f => f.bound.ne h

theorem Fits.energy (f : Fits m z V a) : 0 < a.E :=
  (mul_pos f.mass (root_pos f.charge f.subcritical)).trans_le f.floor

theorem Fits.above (f : Fits m z V a) : -m < a.E :=
  (neg_lt_zero.mpr f.mass).trans f.energy

theorem Fits.least (f : Fits m z V a) : IsLeast (levels m V) a.E :=
  f.radial.least_nodeless f.regular f.source f.pos f.energy f.bound

theorem Fits.localized (f : Fits m z V a) : Localized a.P a.Q :=
  f.radial.localized f.regular f.source f.concave f.pos f.energy f.bound

theorem Fits.cartesian (f : Fits m z V a) : Eigen m a.E V (spinor a.P a.Q spinUp) :=
  f.radial.eigen upper_up

theorem Fits.components (f : Fits m z V a) (r : ℝ) (hr : 0 < r) :
    0 ≤ a.Q r ∧ a.Q r < a.P r :=
  ⟨(f.lower _ hr).1, (f.lower _ hr).2.trans_lt
    (mul_lt_of_lt_one_left (f.pos _ hr) (ratio_lt_one f.charge f.subcritical))⟩

/-- No smoothness, lower cutoff, finite charge radius or shooting data required. -/
theorem orbital_exists (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) :
    ∃ a, Fits m (μ.real univ) (shells μ) a := by
  have v := spherical_source μ
  have w := shells_above_point μ
  have c := potential_continuous v.2
  obtain ⟨E, e, y, u, d⟩ := global_ratio hm hz hu v.1 w c
  have hE := ratio_below_mass hm v.1 (positive_charge μ hz) e.2 u d
  have he := (neg_lt_zero.mpr hm).trans ((mul_pos hm (root_pos hz hu)).trans_le e.1)
  obtain ⟨P, i, p, h⟩ := radial_lift m E c d
  have q (r : ℝ) (hr : 0 < r) : 0 ≤ y r * P r ∧ y r * P r ≤ ratio (μ.real univ) * P r :=
    ⟨mul_nonneg (u r hr).1 (p r hr).le, mul_le_mul_of_nonneg_right (u r hr).2 (p r hr).le⟩
  have l := h.left_lift hm hz hu he hE w p q
  have b := h.right_lift hz he hE w p (fun _ hr => (q _ hr).1)
  exact ⟨⟨E, P, fun r => y r * P r⟩, hm, hz, hu, w, v.1, v.2, e.1, hE, h,
    ⟨l.1, l.2, b.1, b.2, 1, one_pos, Or.inl (p _ one_pos).ne'⟩, i, p, q⟩

/-- Select a representative. Theorems about this selection use only its
proved specification on positive masses and subcritical charges. -/
def orbital (μ : Measure ℝ≥0) (m : ℝ) : Orbital :=
  Classical.epsilon (Fits m (μ.real univ) (shells μ))

theorem orbital_spec (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) :
    Fits m (μ.real univ) (shells μ) (orbital μ m) :=
  Classical.epsilon_spec (orbital_exists μ hm hz hu)

/-- From the charge measure and the mass alone, a least level with both spin
orientations and positive finite total probability. The comparison set is the
regular kappa = -1 sector above -m. -/
theorem spherical_ground (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hm : 0 < m)
    (hz : 0 < μ.real univ) (hu : μ.real univ < 1) :
    ∃ E P Q, IsLeast (levels m (shells μ)) E ∧ m * root (μ.real univ) ≤ E ∧ E < m ∧
      P 1 = 1 ∧ (∀ r, 0 < r → 0 < P r) ∧ Regular P Q ∧ Localized P Q ∧
      Eigen m E (shells μ) (spinor P Q spinUp) ∧
      Eigen m E (shells μ) (spinor P Q spinDn) ∧
      Integrable (fun x => waveCurrent (spinor P Q spinUp x) 0) ∧
      0 < probability (spinor P Q spinUp) := by
  obtain ⟨a, f⟩ := orbital_exists μ hm hz hu
  refine ⟨a.E, a.P, a.Q, f.least, f.floor, f.bound, f.scale, f.pos, f.regular,
    f.localized, f.cartesian, f.radial.eigen upper_down, f.localized.probability_int.1, ?_⟩
  rw [(probability_eq _ _).1]
  exact mul_pos (by positivity) (f.radial.weight_pos f.regular f.localized)

end Zitter.BoundElectron
