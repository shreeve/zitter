/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.HadronRealization
import Zitter.SpectrumCutoff

/-!
# The electron HVP benchmark from a four-dimensional vertex

Use the measured positive spectrum in the once-subtracted dispersion rule.
The soft and ultraviolet limits may be taken together, even before reducing
the four-dimensional integral. The spectral mass is specified in units of m².
-/

noncomputable section
namespace Zitter.Hadronic
open VectorMoment Vertex Real Set MeasureTheory Filter Topology

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {x : X → ℝ}

/-- The diagram with a finite radius R and opposite external momenta ±q.
Here b = m²/t₀ and x(t) = t₀/t, so 1/(b*x(t)) is the squared mass ratio. -/
def hvpDiagram (ν : Measure X) (x : X → ℝ) (m α b R q : ℝ) :=
  cutSpectrum ν (fun _ => 1) (fun t => 1/(b*x t)) R γhatUp m α (breit m (-q)) (breit m q)

theorem hvp_limit {m α b : ℝ} (hm : 0 < m) (hα : 0 ≤ α) (hb : 0 < b)
    (meas : Measurable x) (pos : ∀ᵐ t ∂ν, 0 < x t)
    (h0 : 0 < ∫ t, x t ∂ν) (h1 : 0 < ∫ t, x t ^ 2 ∂ν) (h2 : 0 < ∫ t, x t ^ 3 ∂ν)
    {A : ℝ → ℝ} (uv : Tendsto A (𝓝[>] 0) atTop) :
    Tendsto (fun q => hvpDiagram ν x m α b (A q) q) (𝓝[>] 0) (𝓝 (dispersive ν x α b)) := by
  obtain ⟨_,_,_,_,hi,_⟩ := spectrum_reduction meas pos h0 h1 h2 rfl rfl rfl hb
  have ps : ∀ᵐ t ∂ν, 0 ≤ 1/(b*x t) := pos.mono fun _ p => by positivity
  have ms : Measurable (fun t => 1/(b*x t)) := by fun_prop
  have legs : ∀ᶠ q in 𝓝[>] 0, Q (breit m (-q)) = m ^ 2 ∧ Q (breit m q) = m ^ 2 ∧
      Q (breit m q - breit m (-q)) < 0 := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    refine ⟨breit_shell m (-q), breit_shell m q, ?_⟩
    rw [breit_transfer]
    exact mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos (show 0 < q from hq))
  have soft : Tendsto (fun q => Q (breit m q - breit m (-q))) (𝓝[>] 0) (𝓝 0) := by
    simp only [breit_transfer]
    have t : Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id (x := (0 : ℝ)))
    simpa using (t.pow 2).const_mul (-4 : ℝ)
  have p := cut_spectrum_limit (P := fun q => breit m (-q)) (K := breit m) (by decide) hm
    ((onShellModes_iff hm.ne').mpr (standard_relativistic m)) hα legs soft uv
    (measurable_const (a := (1 : ℝ))) ms (ae_of_all _ (fun _ => zero_le_one)) ps
    (by simpa only [one_mul] using hi)
  simpa only [gammaOf_standard, one_mul, hvpDiagram, dispersive] using p

/-- End-to-end check, with decimal masses in MeV and the 2020 recoil
coupling. Each positive spectrum matching the three central inputs
gives a unique limit in the stated interval, independent of cutoff path. -/
theorem electron_diagram (meas : Measurable x) (pos : ∀ᵐ t ∂ν, 0 < x t)
    (e0 : (∫ t, x t ∂ν) = 0.0007176) (e1 : (∫ t, x t ^ 2 ∂ν) = 0.00011644)
    (e2 : (∫ t, x t ^ 3 ∂ν) = 0.00003041) :
    ∃ a : ℝ, 10 ^ 12 * a ∈ Icc 1.8619212 1.8619229 ∧
      ∀ A : ℝ → ℝ, Tendsto A (𝓝[>] 0) atTop →
        Tendsto (fun q => hvpDiagram ν x 0.51099895069 (1/137.035999206) electronB (A q) q)
          (𝓝[>] 0) (𝓝 a) := by
  exact ⟨_,electron_central meas pos e0 e1 e2,fun _ uv =>
    hvp_limit (by norm_num) (by norm_num) electronB_pos meas pos
      (by linarith) (by linarith) (by linarith) uv⟩

end Zitter.Hadronic
