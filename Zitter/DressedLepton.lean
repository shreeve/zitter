/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.DressedLimit

/-!
# The photon line determined by a subtracted Euclidean loop

The inputs are the regulated four-dimensional Euclidean fermion loop
and its zero-transfer charge prescription. Analyticity and the spacelike
values uniquely fix the line used inside the causal magnetic vertex.
The pair density is obtained here as a representation of that line.
-/

noncomputable section
namespace Zitter.Dressed
open Real Set MeasureTheory Filter Topology ElectronLoop Polarization

variable {M α : ℝ} {C : Fin 4 → SpinMatrix 4}

/-- Spacelike values after removing the inner regulator. -/
def inner (G : Fin 4 → SpinMatrix 4) (M α t : ℝ) :=
  limUnder atTop (fun U => screening G (M^2) U α t)

def pairMass (M z : ℝ) := pairRatio z * M^2

def pairFactor (α z : ℝ) := α/(3*π)*spectral z

/-- Candidate for analytic continuation, in physical squared-mass units. -/
def photon (M α : ℝ) : ℂ → ℂ :=
  resolvent (volume.restrict (Ioo 0 1)) (pairFactor α) (pairMass M)

theorem mass_meas (M : ℝ) : Measurable (pairMass M) := by
  unfold pairMass pairRatio
  fun_prop

theorem factor_meas (α : ℝ) : Measurable (pairFactor α) := by
  unfold pairFactor spectral
  fun_prop

theorem mass_threshold (M : ℝ) :
    ∀ᵐ z ∂volume.restrict (Ioo (0:ℝ) 1), 4*M^2 ≤ pairMass M z := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  exact mul_le_mul_of_nonneg_right (pair_threshold hz).le (sq_nonneg _)

theorem inverse_moment (hm : 0 < M) (α : ℝ) :
    IntegrableOn (fun z => pairFactor α z / pairMass M z) (Ioo 0 1) := by
  let f (z : ℝ) := α/(3*π)* (z^2*(3-z^2))/(4*M^2)
  have c : Continuous f := by unfold f; fun_prop
  have h : IntegrableOn f (Icc 0 1) :=
    c.continuousOn.integrableOn_compact isCompact_Icc
  refine (h.mono_set Ioo_subset_Icc_self).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  have d := speed_gap hz
  unfold f pairFactor pairMass spectral pairRatio
  field_simp

theorem photon_continues (h : Relativistic C M) (hm : 0 < M) (α : ℝ) :
    Continues (inner (gammaOf C) M α) (photon M α) := by
  have b : 0 < 4*M^2 := by positivity
  refine continues_resolvent (factor_meas α) (mass_meas M)
    ((mass_threshold M).mono fun _ hi => b.trans_le hi) (inverse_moment hm α) ?_
  intro t ht
  rw [inner, (cut_representation h hm α ht).limUnder_eq]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  rw [density_weight h hm hz, pair_weight h hm hz]
  rfl

/-- Positive coupling prevents a zero line from matching the Euclidean data. -/
theorem zero_line_fails (h : Relativistic C M) (hm : 0 < M) (ha : 0 < α) :
    ¬ Continues (inner (gammaOf C) M α) (fun _ => 0) := by
  intro g
  have e := g.agrees 1 one_pos
  have p := screening_positive ha (sq_pos_of_pos hm) one_pos
  rw [inner, (screening_limit h hm.ne' (sq_pos_of_pos hm) α one_pos).limUnder_eq,
    mul_zero] at e
  exact p.ne (Complex.ofReal_eq_zero.mp e.symm).symm


variable {P : ℂ → ℂ} {m U : ℝ} {p k : Spacetime}

/-- At every positive ε the arguments are in the region of uniqueness. -/
theorem diagram_eq (h : Relativistic C M) (hm : 0 < M)
    (g : Continues (inner (gammaOf C) M α) P) {ε : ℝ} (hε : 0 < ε)
    (m V : ℝ) (p k : Spacetime) :
    diagram P V (gammaOf C) m α ε p k =
      diagram (photon M α) V (gammaOf C) m α ε p k := by
  have e := g.unique (photon_continues h hm α)
  have j (q : Causal.Space) (x : ℝ) :
      inserted P V (gammaOf C) m ε p k q x =
      inserted (photon M α) V (gammaOf C) m ε p k q x := by
    have o := invariant_mem hε q x 0
    simp only [Complex.ofReal_zero, sub_zero] at o
    simp only [inserted, e o, e (invariant_mem hε q x V)]
  simp only [diagram, j]

/-- At fixed regulator increment and spacelike momentum the usual
dispersive insertion follows from the analytically continued bubble.
The limit on the left is outside both integrations of the outer loop. -/
theorem from_bubble (hm : 0 < m) (hM : 0 < M)
    (outer : Relativistic C m) (loop : Relativistic C M)
    (hα : 0 ≤ α) (hU : 0 ≤ U)
    (hp : Q p = m ^ 2) (hk : Q k = m ^ 2) (ht : Q (k - p) < 0)
    (g : Continues (inner (gammaOf C) M α) P) :
    Tendsto (fun ε => diagram P (U*m^2) (gammaOf C) m α ε p k) (𝓝[>] 0)
      (𝓝 (Causal.leptonVertex (gammaOf C) m M α U p k)) := by
  have a := diagram_limit outer hm (by decide) hp hk ht hα hU
    (factor_meas α) (mass_meas M) (by positivity : 0 < 4*M^2)
    (mass_threshold M) (inverse_moment hM α)
  have e : Causal.leptonVertex (gammaOf C) m M α U p k =
      Causal.spectrum (volume.restrict (Ioo 0 1)) (pairFactor α)
        (fun z => pairMass M z / m^2) U (gammaOf C) m α p k := by
    unfold Causal.leptonVertex Causal.spectrum
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    rw [density_weight loop hM hz, pair_weight loop hM hz]
    have eq : pairRatio z / (m/M)^2 = pairMass M z / m^2 := by
      unfold pairMass
      field_simp
    rw [eq, pairFactor]
  rw [e]
  apply a.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (diagram_eq loop hM g hε m _ p k).symm

end Zitter.Dressed
