/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainMagnetic

/-!
# Bring the full chain back to the real-energy vertex

Keep the charge-subtracted inner loops, the causal outer integration,
and the final static limit in their specified order. There is no exchange
of an infinite perturbation sum with a momentum integral.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop


open Vertex Dressed

variable (S : Species) {m α : ℝ} {n : ℕ} {C : Fin 4 → SpinMatrix 4}
  {A : ℝ → ℝ} {P : ℂ → ℂ}

/-- For arbitrary on-shell legs approaching zero transfer through
spacelike momenta, the static limit gives exactly the nth power moment.
Both earlier limits have been proved in tensor_chain and chain_boundary. -/
theorem causal_chain {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {p k : ι → Spacetime} {U : ι → ℝ}
    (hm : 0 < m) (hα : 0 ≤ α) (hn : 0 < n) (modes : OnShellModes C m)
    (g : Continues (euclidean S (gammaOf C) m α n) P)
    (legs : ∀ᶠ i in l, Q (p i) = m ^ 2 ∧ Q (k i) = m ^ 2 ∧ Q (k i - p i) < 0)
    (soft : Tendsto (fun i => Q (k i - p i)) l (𝓝 0)) (uv : Tendsto U l atTop) :
    Tendsto (fun i => value P (U i) (gammaOf C) m α (p i) (k i)) l
      (𝓝 (contribution S α n)) := by
  have z : Measurable (fun v : ℝ => 1/v) := by fun_prop
  have a := spectral_moment S α hn
  rw [← a.2]
  refine (Causal.spectrum_limit (by decide) hm modes hα legs soft uv (weight_meas S α n) z
    (Cut.interior_ae.mono (fun _ h => one_div_pos.mpr h.1)) a.1).congr' ?_
  filter_upwards [legs, uv.eventually (eventually_ge_atTop 0)] with i e u
  exact (chain_boundary S ((onShellModes_iff hm.ne').mp modes) hm hn g hα u e.1 e.2.1
    e.2.2).limUnder_eq.symm

private theorem soft_legs (m : ℝ) :
    (∀ᶠ b in 𝓝[>] (0 : ℝ), Q (breit m (-b)) = m ^ 2 ∧ Q (breit m b) = m ^ 2 ∧
      Q (breit m b - breit m (-b)) < 0) ∧
    Tendsto (fun b => Q (breit m b - breit m (-b))) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · filter_upwards [self_mem_nhdsWithin] with b hb
    refine ⟨breit_shell _ _, breit_shell _ _, ?_⟩
    rw [breit_transfer]
    exact mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos (show 0 < b from hb))
  simp only [breit_transfer]
  have t : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  simpa using (t.pow 2).const_mul (-4 : ℝ)

/-- The two outer limits exist and determine a unique anomaly, for every
analytic continuation of the Euclidean data, in the standard representation. -/
theorem diagram_iff (hm : 0 < m) (hα : 0 ≤ α) (hn : 0 < n)
    (g : Continues (euclidean S γhatUp m α n) P)
    (uv : Tendsto A (𝓝[>] 0) atTop) (a : ℝ) :
    (∃ F : ℝ → ℝ, (∀ᶠ b in 𝓝[>] (0 : ℝ), Tendsto (fun ε =>
        diagram P (A b*m^2) γhatUp m α ε (breit m (-b)) (breit m b))
        (𝓝[>] 0) (𝓝 (F b))) ∧ Tendsto F (𝓝[>] 0) (𝓝 a)) ↔
    a = contribution S α n := by
  rw [← gammaOf_standard] at g ⊢
  have legs := soft_legs m
  have h := standard_relativistic m
  let F := fun b => value P (A b) (gammaOf standardCoeffs) m α (breit m (-b)) (breit m b)
  have l : Tendsto F (𝓝[>] 0) (𝓝 (contribution S α n)) :=
    causal_chain S (p := fun b => breit m (-b)) (k := breit m) hm hα hn
      ((onShellModes_iff hm.ne').mpr h) g legs.1 legs.2 uv
  have t : ∀ᶠ b in 𝓝[>] (0 : ℝ), Tendsto (fun ε =>
      diagram P (A b*m^2) (gammaOf standardCoeffs) m α ε (breit m (-b)) (breit m b))
      (𝓝[>] 0) (𝓝 (F b)) := by
    filter_upwards [legs.1,uv.eventually (eventually_ge_atTop 0)] with b e u
    have k := chain_boundary S h hm hn g hα u e.1 e.2.1 e.2.2
    change Tendsto _ _ (𝓝 (limUnder _ _))
    rw [k.limUnder_eq]
    exact k
  constructor
  · rintro ⟨G,k,j⟩
    refine tendsto_nhds_unique (j.congr' ?_) l
    filter_upwards [k,t] with b u v
    exact tendsto_nhds_unique u v
  rintro rfl
  exact ⟨F,t,l⟩

end Zitter.BubbleChain
