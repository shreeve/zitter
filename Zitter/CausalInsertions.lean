/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.CausalSpectrum
import Zitter.PairDensity
import Zitter.LeptonPrediction
import Zitter.HadronDiagram

/-!
# Vacuum-polarization insertions with the real-time outer vertex

The two-body cut or hadronic moments and the dispersion rule are the
physical inputs for the insertion. The outer vertex starts with three
real-time propagators. The +iε boundary value precedes the spectral
integral. UV removal and the static limit are joint.
-/

noncomputable section
namespace Zitter.Causal
open MeasureTheory Set Vertex VectorMoment Real Filter Topology ElectronLoop

variable {C : Fin 4 → SpinMatrix 4} {m M α R : ℝ}

def leptonVertex (G : Fin 4 → SpinMatrix 4) (m M α U : ℝ) (p k : Spacetime) :=
  spectrum (volume.restrict (Ioo (0 : ℝ) 1)) (densityWeight G M α)
    (fun z => pairRatio z / (m/M)^2) U G m α p k

/-- One virtual lepton pair. No magnetic-moment measurements enter. -/
theorem causal_lepton {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {P K : ι → Spacetime} {A : ι → ℝ}
    (hm : 0 < m) (hM : 0 < M) (outer : OnShellModes C m) (inner : OnShellModes C M)
    (hα : 0 ≤ α) (legs : ∀ᶠ i in l, Q (P i) = m ^ 2 ∧ Q (K i) = m ^ 2 ∧ Q (K i - P i) < 0)
    (soft : Tendsto (fun i => Q (K i - P i)) l (𝓝 0)) (uv : Tendsto A l atTop) :
    Tendsto (fun i => leptonVertex (gammaOf C) m M α (A i) (P i) (K i)) l
      (𝓝 ((α/π)^2 * lepton ((m/M)^2))) := by
  let ν := volume.restrict (Ioo (0 : ℝ) 1)
  let s (z : ℝ) := pairRatio z / (m/M)^2
  let w (z : ℝ) := α/(3*π) * spectral z
  have ms : Measurable s := by unfold s pairRatio; fun_prop
  have mw : Measurable w := by unfold w spectral; fun_prop
  have ps : ∀ᵐ z ∂ν, 0 < s z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact div_pos (by linarith [pair_threshold hz]) (by positivity)
  have hi : Integrable (fun z => w z * moment (s z)) ν := by
    simp only [w, s, mul_assoc (α/(3*π))]
    exact (lepton_integrable (by positivity)).const_mul _
  rw [← static_value]
  refine (spectrum_limit (by decide) hm outer hα legs soft uv mw ms ps hi).congr' ?_
  apply Eventually.of_forall
  intro i
  unfold leptonVertex spectrum
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
  have g := (onShellModes_iff hM.ne').mp inner
  rw [density_weight g hM hz, pair_weight g hM hz]

private theorem breit_legs (m : ℝ) :
    (∀ᶠ b in 𝓝[>] (0 : ℝ), Q (breit m (-b)) = m ^ 2 ∧ Q (breit m b) = m ^ 2 ∧
      Q (breit m b - breit m (-b)) < 0) ∧
    Tendsto (fun b => Q (breit m b - breit m (-b))) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · filter_upwards [self_mem_nhdsWithin] with b hb
    refine ⟨breit_shell m (-b), breit_shell m b, ?_⟩
    rw [breit_transfer]
    exact mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos (show 0 < b from hb))
  · simp only [breit_transfer]
    have t : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id (x := (0 : ℝ)))
    simpa using (t.pow 2).const_mul (-4 : ℝ)

/-- Equivalence of the causal and reduced prescriptions for every lepton mass. -/
theorem causal_lepton_iff (hm : 0 < m) (hM : 0 < M) (hα : 0 ≤ α)
    {A : ℝ → ℝ} (uv : Tendsto A (𝓝[>] 0) atTop) (a : ℝ) :
    Tendsto (fun b => leptonVertex γhatUp m M α (A b) (breit m (-b)) (breit m b))
      (𝓝[>] 0) (𝓝 a) ↔ a = (α/π)^2 * lepton ((m/M)^2) := by
  have h := causal_lepton (P := fun b => breit m (-b)) (K := breit m) hm hM
    ((onShellModes_iff hm.ne').mpr (standard_relativistic m))
    ((onShellModes_iff hM.ne').mpr (standard_relativistic M)) hα
    (breit_legs m).1 (breit_legs m).2 uv
  rw [gammaOf_standard] at h
  exact ⟨fun t => tendsto_nhds_unique t h, fun e => e.symm ▸ h⟩

/-- Exact equal-mass contribution of this one two-loop insertion. -/
theorem causal_pair (hm : 0 < m) (hα : 0 ≤ α) {A : ℝ → ℝ}
    (uv : Tendsto A (𝓝[>] 0) atTop) (a : ℝ) :
    Tendsto (fun b => leptonVertex γhatUp m m α (A b) (breit m (-b)) (breit m b))
      (𝓝[>] 0) (𝓝 a) ↔ a = (α/π)^2 * (119/36 - π^2/3) := by
  rw [causal_lepton_iff hm hm hα uv, div_self hm.ne', one_pow, equal_mass]

/-- End-to-end muon-loop interval with the stated mass and coupling inputs. -/
theorem causal_muon (hm : 0 < m) (hM : 0 < M)
    (h : m / M ∈ Icc (0.00483633159 : ℝ) 0.00483633181)
    (hr : R ∈ Icc (137.035999195 : ℝ) 137.035999217) :
    ∃ a : ℝ, 10 ^ 12 * a ∈ Icc 2.80424483 2.80424511 ∧
      ∀ A : ℝ → ℝ, Tendsto A (𝓝[>] 0) atTop →
        ∀ v : ℝ, Tendsto (fun b => leptonVertex γhatUp m M (1/R) (A b)
          (breit m (-b)) (breit m b)) (𝓝[>] 0) (𝓝 v) ↔ v = a := by
  obtain ⟨a,ha,unique⟩ := muon_prediction hm hM h hr
  have p : 0 ≤ 1/R := one_div_nonneg.mpr (by linarith [hr.1])
  refine ⟨a,ha,fun _ uv v => ?_⟩
  rw [causal_lepton_iff hm hM p uv, ← unique v, lepton_iff hm hM p]

open Hadronic

/-- The leading hadronic insertion, using the three nominal moments.
Only the outer QED diagram follows from the real-time vertex. -/
theorem causal_hadron {X : Type*} [MeasurableSpace X] {ν : Measure X} {x : X → ℝ}
    (meas : Measurable x) (pos : ∀ᵐ t ∂ν, 0 < x t)
    (e0 : (∫ t, x t ∂ν) = 0.0007176) (e1 : (∫ t, x t ^ 2 ∂ν) = 0.00011644)
    (e2 : (∫ t, x t ^ 3 ∂ν) = 0.00003041) :
    ∃ a : ℝ, 10 ^ 12 * a ∈ Icc 1.8619212 1.8619229 ∧
      ∀ A : ℝ → ℝ, Tendsto A (𝓝[>] 0) atTop →
        Tendsto (fun b => spectrum ν (fun _ => 1) (fun t => 1/(electronB*x t)) (A b) γhatUp
          0.51099895069 (1/137.035999206) (breit 0.51099895069 (-b)) (breit 0.51099895069 b))
          (𝓝[>] 0) (𝓝 a) := by
  refine ⟨_,electron_central meas pos e0 e1 e2,?_⟩
  intro A uv
  let m := (0.51099895069 : ℝ)
  have hm : 0 < m := by norm_num [m]
  obtain ⟨_,_,_,_,hi,_⟩ := spectrum_reduction meas pos (by norm_num) (by norm_num) (by norm_num)
    e0 e1 e2 electronB_pos
  have ps : ∀ᵐ t ∂ν, 0 < 1/(electronB*x t) :=
    pos.mono fun _ p => one_div_pos.mpr (mul_pos electronB_pos p)
  have h := spectrum_limit (P := fun b => breit m (-b)) (K := breit m) (by decide) hm
    ((onShellModes_iff hm.ne').mpr (standard_relativistic m))
    (show 0 ≤ (1/137.035999206 : ℝ) by norm_num) (breit_legs m).1 (breit_legs m).2 uv
    (measurable_const (a := (1 : ℝ))) (by fun_prop) ps (by simpa only [one_mul] using hi)
  simpa only [dispersive, one_mul, gammaOf_standard] using h

end Zitter.Causal
