/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundHellmann

/-!
# The reduced g shift as a logarithmic size derivative
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

/-- Fractional finite-size shift of the 1s energy, in units of the rest energy. -/
def finiteShift (μ : Measure ℝ≥0) (m : ℝ) :=
  (orbital μ m).E / m - root (μ.real univ)

/-- What remains of the energy shift after removing the leading scaling power. -/
def scaledShift (μ : Measure ℝ≥0) (m : ℝ) :=
  finiteShift μ m / m ^ (2 * root (μ.real univ))

variable {m n B : ℝ}

theorem orbital_sign (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hz : 0 < μ.real univ)
    (hs : 4 * (μ.real univ) ^ 2 < 3) (hm : 0 < m) (hB : B ≠ 0) :
    let z := μ.real univ
    let g := magneticG μ B m
    let e := (orbital μ m).E / m
    reducedShift z g e ≤ 0 ∧ (reducedShift z g e = 0 ↔ μ (Ioi 0) = 0) ∧
    (μ (Ioi 0) = 0 → finiteShift μ m = 0 ∧ g = diracG z) ∧
    (μ (Ioi 0) ≠ 0 → 0 < finiteShift μ m ∧ 4 / 3 * finiteShift μ m < g - diracG z ∧
      reducedShift z g e < 0) := by
  have f := orbital_spec μ hm hz (subcritical hz hs).1
  obtain ⟨t, i, p, q⟩ := reduced_g_sign μ hz hs hm f.above hB f.cartesian f.regular f.pos
  exact ⟨t, i, fun h => ⟨(p h).1, sub_eq_zero.mp (p h).2⟩,
    fun h => ⟨(q h).1, (q h).2.1, sub_neg.mpr (q h).2.2⟩⟩

theorem finite_derivative (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hz : 0 < μ.real univ)
    (hu : μ.real univ < 1) (hm : 0 < m) (hB : B ≠ 0) :
    HasDerivAt (finiteShift μ) ((inferred (magneticG μ B m) - (orbital μ m).E / m) / m) m := by
  have f := orbital_spec μ hm hz hu
  have i := mass_derivative μ hm hz hu
  refine ((i.fun_div (hasDerivAt_id' m) hm.ne').sub_const (root (μ.real univ))).congr_deriv ?_
  rw [magneticG, f.radial.inferred_mean f.regular f.localized hm hB]
  field_simp

/-- The reduced g residual measures exactly the departure of the binding shift
from the power law. There is no expansion in the nuclear radius or charge. -/
theorem reduced_derivative (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hz : 0 < μ.real univ)
    (hu : μ.real univ < 1) (hm : 0 < m) (hB : B ≠ 0) :
    let z := μ.real univ
    let ρ := reducedShift z (magneticG μ B m) ((orbital μ m).E / m)
    HasDerivAt (scaledShift μ) (3 / 4 * ρ / (m * m ^ (2 * root z))) m := by
  let p := 2 * root (μ.real univ)
  have i := finite_derivative μ hz hu hm hB
  have v := Real.hasDerivAt_rpow_const (p := p) (Or.inl hm.ne')
  refine (i.fun_div v (rpow_pos_of_pos hm _).ne').congr_deriv ?_
  rw [Real.rpow_sub_one hm.ne']
  unfold p finiteShift reducedShift inferred diracG
  field_simp
  ring

/-- For any extended spherical charge, the fractional shift strictly increases
with mass, while the coefficient obtained by dividing by m^(2 gamma) decreases. -/
theorem mass_power_law (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hz : 0 < μ.real univ)
    (hs : 4 * (μ.real univ) ^ 2 < 3) (h : μ (Ioi 0) ≠ 0) :
    StrictMonoOn (finiteShift μ) (Ioi 0) ∧ StrictAntiOn (scaledShift μ) (Ioi 0) := by
  have u := (subcritical hz hs).1
  have d := fun r hr => finite_derivative μ hz u (m := r) hr one_ne_zero
  have e := fun r hr => reduced_derivative μ hz u (m := r) hr one_ne_zero
  constructor
  · refine strictMonoOn_of_deriv_pos (convex_Ioi _)
      (fun _ hr => (d _ hr).continuousAt.continuousWithinAt) ?_
    intro r hr
    have p : 0 < r := interior_subset hr
    have i := ((orbital_sign μ hz hs p one_ne_zero).2.2.2 h).2.1
    rw [(d r p).deriv]
    apply div_pos _ p
    unfold finiteShift diracG at i
    unfold inferred
    linarith only [i]
  · refine strictAntiOn_of_deriv_neg (convex_Ioi _)
      (fun _ hr => (e _ hr).continuousAt.continuousWithinAt) ?_
    intro r hr
    have p : 0 < r := interior_subset hr
    have i := ((orbital_sign μ hz hs p one_ne_zero).2.2.2 h).2.2
    rw [(e r p).deriv]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) i) (by positivity)

/-- Any two positive masses, any common extended spherical source. -/
theorem two_masses (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (hz : 0 < μ.real univ)
    (hs : 4 * (μ.real univ) ^ 2 < 3) (h : μ (Ioi 0) ≠ 0) (hm : 0 < m) (hn : m < n) :
    0 < finiteShift μ m ∧ finiteShift μ m < finiteShift μ n ∧
    finiteShift μ n < (n / m) ^ (2 * root (μ.real univ)) * finiteShift μ m := by
  have u := mass_power_law μ hz hs h
  have x := hm.trans hn
  refine ⟨((orbital_sign μ hz hs hm one_ne_zero).2.2.2 h).1, u.1 hm x hn, ?_⟩
  have t := u.2 hm x hn
  unfold scaledShift at t
  rw [Real.div_rpow x.le hm.le, div_mul_eq_mul_div,
    lt_div_iff₀ (rpow_pos_of_pos hm _), mul_comm (n ^ _)]
  exact (div_lt_div_iff₀ (rpow_pos_of_pos x _) (rpow_pos_of_pos hm _)).mp t

end Zitter.BoundElectron
