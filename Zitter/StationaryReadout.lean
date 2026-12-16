/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.StationarySource
import Zitter.LocalSource

/-!
# Identifying the mass of a finite stationary Maxwell–Dirac current

An always-silent first derivative test forces a second route.
Fix the density equation at any reference point. One additional
component on the same spatial slice then suffices for both mass
and squared charge. The chosen spinor entries may differ between
the two points. Their nonvanishing is visible on the diagonal
of the local density matrix.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology CorrelationCircle Real

private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime
variable {ψ φ : Spinor} {a b : Pot} {q p m n : ℝ} {x : Spacetime}
variable {t d c : ℝ} {y : Space}
variable {z : Spacetime} {k l : Fin 4}

/-- Two scalar equations at possibly different events and
in possibly different density charts. Neither the mass nor the
charge magnitude is required as an input to either quotient. -/
theorem two_event_mass_charge (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ)
    (sx : scalarDensity (ψ x) ≠ 0) (sz : scalarDensity (ψ z) ≠ 0)
    (kx : ψ x k ≠ 0) (lz : ψ z l ≠ 0) (i j : Fin 4) :
    let D := densityMatrix ∘ ψ
    let J := matrixCurrent ∘ D
    let C := fieldCurrent (massDirection ∘ D)
    let K := fun r => fieldCurrent (chartPotential D r)
    let Δ := J x i * C z j - J z j * C x i
    Δ ≠ 0 →
      (J x i * K l z j - J z j * K k x i) / Δ = m ∧
      (K k x i * C z j - K l z j * C x i) / Δ = q ^ 2 := by
  intro D J C K Δ nz
  have u : K k x = (q ^ 2) • J x + m • C x := density_source_identity eq src hψ ha sx kx
  have v : K l z = (q ^ 2) • J z + m • C z := density_source_identity eq src hψ ha sz lz
  rw [u,v,div_eq_iff nz,div_eq_iff nz]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Δ]
  constructor <;> ring

/-- An alternative stated in terms of observations.
The first derivative test succeeds somewhere, or every reference
location admits a second independent scalar equation on the same
slice. No time-independence of the phase or physical potential,
falloff law, spatial symmetry or assumed value of q² enters. -/
theorem stationary_density_readout
    (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hq : q ≠ 0)
    (static : ∀ z (r : ℝ), waveCurrent (ψ (z + r • basis 0)) = waveCurrent (ψ z))
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0))
    (occ : ∀ z, waveCurrent (ψ z) 0 ≠ 0)
    (u : Space) :
    let D := densityMatrix ∘ ψ
    let J := matrixCurrent ∘ D
    let C := fieldCurrent (massDirection ∘ D)
    let K := fun k => fieldCurrent (chartPotential D k)
    let x := slice t u
    (∃ z, coherenceMass (D z) (densityJet D z) = some m) ∨
      ((∀ z, scalarDensity (ψ z) ≠ 0) ∧
        ∃ (v : Space) (j k l : Fin 4),
          let y := slice t v
          let Δ := J x 0 * C y j - J y j * C x 0
          ψ x k ≠ 0 ∧ ψ y l ≠ 0 ∧ Δ ≠ 0 ∧
          (J x 0 * K l y j - J y j * K k x 0) / Δ = m ∧
          (K k x 0 * C y j - K l y j * C x 0) / Δ = q ^ 2) := by
  intro D J C K x
  by_cases test : ∃ z, scalarDensity (ψ z) = 0 ∨ Q (waveCurrent (ψ z)) ≠ scalarDensity (ψ z) ^ 2
  · obtain ⟨z,p⟩ := test
    left
    refine ⟨z,?_⟩
    exact (coherenceMass_dirac eq z).trans (ite_eq_left ⟨occ z,p⟩)
  push Not at test
  have hs := fun z => (test z).1
  obtain ⟨v,j,det⟩ := stationary_source_rank eq src ha hψ hq static hi hs (fun z => (test z).2) u
  obtain ⟨k,hk⟩ := scalar_component_exists (hs x)
  obtain ⟨l,hl⟩ := scalar_component_exists (hs (slice t v))
  exact Or.inr ⟨hs,v,j,k,l,hk,hl,det,two_event_mass_charge eq src ha hψ (hs _) (hs _)
    hk hl 0 j det⟩

private theorem local_charge_after_mass
    (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ)
    (eq' : DiracMatrixA n 1 p b φ) (src' : MaxwellSource p b φ)
    (hb : ContDiff ℝ 2 b) (hφ : ContDiff ℝ 2 φ)
    (obs : densityMatrix ∘ ψ =ᶠ[𝓝 x] densityMatrix ∘ φ)
    (hs : scalarDensity (ψ x) ≠ 0) (same : m = n) : q ^ 2 = p ^ 2 := by
  have h := congrFun (local_matrix_source eq eq' src src' hψ hφ ha hb obs hs) 0
  rw [same,sub_self,zero_smul,Pi.zero_apply,Pi.smul_apply,smul_eq_mul] at h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (scalar_density_nonzero hs))).symm

/-- At most two arbitrarily small spacetime neighborhoods suffice
to rule out every different mass. If the scalar is ever nonzero,
the same neighborhoods also identify the squared charge. Both
neighborhoods are selected by the original solution alone. -/
theorem stationary_two_neighborhoods
    (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hq : q ≠ 0)
    (static : ∀ z (r : ℝ), waveCurrent (ψ (z + r • basis 0)) = waveCurrent (ψ z))
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0))
    (occ : ∀ z, waveCurrent (ψ z) 0 ≠ 0) :
    ∃ x z : Spacetime, ∀ (n p : ℝ) (b : Pot) (φ : Spinor),
      DiracMatrixA n 1 p b φ → MaxwellSource p b φ → ContDiff ℝ 2 b → ContDiff ℝ 2 φ →
      densityMatrix ∘ ψ =ᶠ[𝓝 x] densityMatrix ∘ φ →
      densityMatrix ∘ ψ =ᶠ[𝓝 z] densityMatrix ∘ φ →
      m = n ∧ ((∃ w, scalarDensity (ψ w) ≠ 0) → q ^ 2 = p ^ 2) := by
  by_cases test : ∃ z, scalarDensity (ψ z) = 0 ∨ Q (waveCurrent (ψ z)) ≠ scalarDensity (ψ z) ^ 2
  · obtain ⟨x,u⟩ := test
    obtain ⟨z,hz⟩ : ∃ z, (∃ w, scalarDensity (ψ w) ≠ 0) → scalarDensity (ψ z) ≠ 0 := by
      by_cases h : ∃ w, scalarDensity (ψ w) ≠ 0
      · exact ⟨h.choose,fun _ => h.choose_spec⟩
      exact ⟨x,fun e => False.elim (h e)⟩
    refine ⟨x,z,?_⟩
    intro n p b φ eq' src' hb hφ dx dz
    have ne := density_jet_unique_mass eq eq' ⟨occ x,u⟩ dx.eq_of_nhds (densityJet_congr_at dx)
    exact ⟨ne,fun h => local_charge_after_mass eq src ha hψ eq' src' hb hφ dz (hz h) ne⟩
  push Not at test
  have hs := fun z => (test z).1
  obtain ⟨v,j,nz⟩ := stationary_source_rank eq src ha hψ hq static hi hs
    (fun z => (test z).2) 0
  let x := slice t 0
  let z := slice t v
  refine ⟨x,z,?_⟩
  intro n p b φ eq' src' hb hφ dx dz
  have h := congrFun (local_matrix_source eq eq' src src' hψ hφ ha hb dx (hs x)) 0
  have k := congrFun (local_matrix_source eq eq' src src' hψ hφ ha hb dz (hs z)) j
  simp only [Pi.smul_apply,smul_eq_mul] at h k
  let C := fieldCurrent (massDirection ∘ densityMatrix ∘ ψ)
  have ne : m = n := by
    have d : waveCurrent (ψ x) 0 * C z j - waveCurrent (ψ z) j * C x 0 ≠ 0 := by
      simpa only [C,x,z,Function.comp_apply,density_current] using nz
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (m-n) *
      (waveCurrent (ψ x) 0 * C z j - waveCurrent (ψ z) j * C x 0) = 0 from ?_)).resolve_right d
    unfold C
    linear_combination waveCurrent (ψ z) j * h - waveCurrent (ψ x) 0 * k
  exact ⟨ne,fun _ => local_charge_after_mass eq src ha hψ eq' src' hb hφ dx (hs x) ne⟩

/-- Uniqueness for a given calibrated density history. Only the
first solution needs the stated global hypotheses. The competing
charge can be arbitrary, even zero. -/
theorem stationary_density_mass_unique
    (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hq : q ≠ 0)
    (static : ∀ z (r : ℝ), waveCurrent (ψ (z + r • basis 0)) = waveCurrent (ψ z))
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0))
    (occ : ∀ z, waveCurrent (ψ z) 0 ≠ 0)
    (eq' : DiracMatrixA n 1 p b φ) (src' : MaxwellSource p b φ)
    (hb : ContDiff ℝ 2 b) (hφ : ContDiff ℝ 2 φ)
    (obs : densityMatrix ∘ ψ = densityMatrix ∘ φ) :
    m = n ∧ ((∃ w, scalarDensity (ψ w) ≠ 0) → q ^ 2 = p ^ 2) := by
  obtain ⟨x,z,h⟩ := stationary_two_neighborhoods eq src ha hψ hq static hi occ
  exact h n p b φ eq' src' hb hφ (EventuallyEq.of_eq obs) (EventuallyEq.of_eq obs)

end Zitter.SelfField
