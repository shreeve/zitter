/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ElectronIntegral
import Zitter.SpectrumCutoff
import Zitter.LeptonKernel

/-!
# A two-loop electron magnetic contribution from a pair cut and a vertex

The physical inputs are the order-e² projected vertex prescription, the
two-body cut with its phase space, and the once-subtracted dispersion rule.
The spin traces, weight, spectral superposition, convergence, limit and
constant are derived. There is no fit to a measured magnetic moment.
-/

noncomputable section
namespace Zitter.ElectronLoop
open Vertex VectorMoment Set Real MeasureTheory Filter Topology

variable {C : Fin 4 → SpinMatrix 4} {m M α : ℝ}

/-- The spin-dependent spectral integral before the static limit. The outer
lepton has mass m. The pair in the photon propagator has mass M per particle.
Both have the same squared charge. -/
def leptonDiagram (A : Fin 4 → SpinMatrix 4) (m M α : ℝ) (p k : Spacetime) :=
  superpose (volume.restrict (Ioo (0 : ℝ) 1)) (pairWeight A M α)
    (fun z => pairRatio z / (m/M)^2) A m α p k

/-- Electron loop with an electron on the external legs. -/
def pairDiagram (A : Fin 4 → SpinMatrix 4) (m α : ℝ) := leptonDiagram A m m α

private theorem reduce (h : Relativistic C M) (hM : 0 < M) (m α : ℝ) (p k : Spacetime) :
    leptonDiagram (gammaOf C) m M α p k = superpose (volume.restrict (Ioo (0 : ℝ) 1))
      (fun z => α/(3*π) * spectral z) (fun z => pairRatio z / (m/M)^2) (gammaOf C) m α p k := by
  unfold leptonDiagram superpose
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  rw [pair_weight h hM hz]

theorem static_value (α d : ℝ) :
    α/(2*π) * (∫ z : ℝ in Ioo 0 1, α/(3*π) * spectral z * moment (pairRatio z / d)) =
      (α/π)^2 * lepton d := by
  have e (z : ℝ) : α/(3*π) * spectral z * moment (pairRatio z / d) =
      (2*α/π) * (spectral z / 6 * moment (pairRatio z / d)) := by ring
  simp_rw [e]
  rw [integral_const_mul, lepton]
  ring

/-- Reduction for arbitrary positive masses. The same kinetic matrices
must realize the free equation for the two masses. -/
theorem two_loop_lepton {ι : Type*} {l : Filter ι} {P K : ι → Spacetime}
    (hm : 0 < m) (hM : 0 < M) (outer : OnShellModes C m) (inner : OnShellModes C M)
    (hα : 0 ≤ α) (legs : ∀ᶠ i in l, Q (P i) = m ^ 2 ∧ Q (K i) = m ^ 2 ∧ Q (K i - P i) < 0)
    (soft : Tendsto (fun i => Q (K i - P i)) l (𝓝 0)) :
    Tendsto (fun i => leptonDiagram (gammaOf C) m M α (P i) (K i)) l
      (𝓝 ((α/π)^2 * lepton ((m/M)^2))) := by
  simp_rw [reduce ((onShellModes_iff hM.ne').mp inner) hM, ← static_value α]
  refine spectral_limit (by decide) hm outer hα legs soft
    (by unfold spectral; fun_prop) (by unfold pairRatio; fun_prop) ?_ ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact mul_nonneg (by positivity) (spectral_pos hz).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact div_nonneg (by linarith [pair_threshold hz]) (sq_nonneg _)
  · simp_rw [mul_assoc (α/(3*π))]
    exact (lepton_integrable (by positivity)).const_mul _

theorem equal_mass : lepton 1 = 119/36 - π^2/3 := by
  simpa only [lepton, div_one] using spectral_exact

/-- The equal-mass electron loop contributes (α/π)²(119/36 - π²/3)
to the anomaly. The input matrices can be any four-component realization
of the free massive dispersion relation. -/
theorem two_loop_pair {ι : Type*} {l : Filter ι} {P K : ι → Spacetime}
    (hm : 0 < m) (modes : OnShellModes C m) (hα : 0 ≤ α)
    (legs : ∀ᶠ i in l, Q (P i) = m ^ 2 ∧ Q (K i) = m ^ 2 ∧ Q (K i - P i) < 0)
    (soft : Tendsto (fun i => Q (K i - P i)) l (𝓝 0)) :
    Tendsto (fun i => pairDiagram (gammaOf C) m α (P i) (K i)) l
      (𝓝 ((α/π)^2 * (119/36 - π^2/3))) := by
  have h := two_loop_lepton hm hm modes modes hα legs soft
  rw [div_self hm.ne', one_pow, equal_mass] at h
  exact h

/-- A nonempty approach with explicit Dirac matrices. This rules out
any other answer for this insertion at the prescribed coupling. -/
theorem lepton_iff (hm : 0 < m) (hM : 0 < M) (hα : 0 ≤ α) (a : ℝ) :
    Tendsto (fun b : ℝ => leptonDiagram γhatUp m M α (breit m (-b)) (breit m b))
      (𝓝[>] 0) (𝓝 a) ↔ a = (α/π)^2 * lepton ((m/M)^2) := by
  have h : Tendsto (fun b : ℝ => leptonDiagram γhatUp m M α (breit m (-b)) (breit m b))
      (𝓝[>] 0) (𝓝 ((α/π)^2 * lepton ((m/M)^2))) := by
    rw [← gammaOf_standard]
    apply two_loop_lepton (P := fun b => breit m (-b)) (K := breit m) hm hM
      ((onShellModes_iff hm.ne').mpr (standard_relativistic m))
      ((onShellModes_iff hM.ne').mpr (standard_relativistic M)) hα
    · filter_upwards [self_mem_nhdsWithin] with b hb
      have p : 0 < b := hb
      refine ⟨breit_shell m (-b), breit_shell m b, ?_⟩
      rw [breit_transfer]
      exact mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos p)
    · simp only [breit_transfer]
      have t : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id (x := (0 : ℝ)))
      simpa using (t.pow 2).const_mul (-4 : ℝ)
  exact ⟨fun t => tendsto_nhds_unique t h, fun e => e.symm ▸ h⟩

/-- The electron-pair result with the standard four matrices. -/
theorem pair_iff (hm : 0 < m) (hα : 0 ≤ α) (a : ℝ) :
    Tendsto (fun b : ℝ => pairDiagram γhatUp m α (breit m (-b)) (breit m b))
      (𝓝[>] 0) (𝓝 a) ↔ a = (α/π)^2 * (119/36 - π^2/3) := by
  rw [pairDiagram, lepton_iff hm hm hα, div_self hm.ne', one_pow, equal_mass]

/-- At nonzero coupling the pair cannot be discarded. -/
theorem pair_nonzero (hm : 0 < m) (hα : 0 < α) :
    ¬ Tendsto (fun b : ℝ => pairDiagram γhatUp m α (breit m (-b)) (breit m b))
      (𝓝[>] 0) (𝓝 0) := by
  rw [pair_iff hm hα.le]
  have p : 0 < 119/36 - π^2/3 := by linarith [coefficient_range.1]
  exact (mul_pos (sq_pos_of_pos (div_pos hα pi_pos)) p).ne

/-- The same two-loop coefficient from the unreduced four-momentum integral.
The regulator is still present when the pair spectrum is integrated. -/
theorem cut_lepton_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {P K : ι → Spacetime} {A : ι → ℝ}
    (hm : 0 < m) (hM : 0 < M) (outer : OnShellModes C m) (inner : OnShellModes C M)
    (hα : 0 ≤ α) (legs : ∀ᶠ i in l, Q (P i) = m ^ 2 ∧ Q (K i) = m ^ 2 ∧ Q (K i - P i) < 0)
    (soft : Tendsto (fun i => Q (K i - P i)) l (𝓝 0)) (uv : Tendsto A l atTop) :
    Tendsto (fun i => cutSpectrum (volume.restrict (Ioo (0 : ℝ) 1))
      (pairWeight (gammaOf C) M α) (fun z => pairRatio z / (m/M)^2) (A i)
      (gammaOf C) m α (P i) (K i)) l (𝓝 ((α/π)^2 * lepton ((m/M)^2))) := by
  let u := volume.restrict (Ioo (0 : ℝ) 1)
  let s (z : ℝ) := pairRatio z / (m/M)^2
  let w (z : ℝ) := α/(3*π) * spectral z
  have mw : Measurable w := by unfold w spectral; fun_prop
  have ms : Measurable s := by unfold s pairRatio; fun_prop
  have pw : ∀ᵐ z ∂u, 0 ≤ w z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact mul_nonneg (by positivity) (spectral_pos hz).le
  have ps : ∀ᵐ z ∂u, 0 ≤ s z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact div_nonneg (by linarith [pair_threshold hz]) (sq_nonneg _)
  have hi : Integrable (fun z => w z * moment (s z)) u := by
    simp only [w,s,mul_assoc (α/(3*π))]
    exact (lepton_integrable (by positivity)).const_mul _
  rw [← static_value]
  refine (cut_spectrum_limit (by decide) hm outer hα legs soft uv mw ms pw ps hi).congr' ?_
  filter_upwards with i
  unfold cutSpectrum
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  rw [pair_weight ((onShellModes_iff hM.ne').mp inner) hM hz]

end Zitter.ElectronLoop
