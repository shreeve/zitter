/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BubbleCharge
import Zitter.CausalInsertions

/-!
# Independent spacelike and dispersive calculations of one insertion

In the spacelike formula the electron polarization is still a
four-dimensional fermion loop, with both auxiliary masses present.
In the dispersive formula the outer vertex still has all three
real-time propagators. The two limits agree at all positive masses.
-/

noncomputable section
namespace Zitter.Polarization
open Vertex Set MeasureTheory Real Filter Topology MassScale ElectronLoop

variable {C : Fin 4 → SpinMatrix 4} {m M d U α : ℝ}

/-- Spacelike insertion into the static magnetic kernel. The charge
subtraction and momentum integral over the inner loop are in screening. -/
def foldedBubble (G : Fin 4 → SpinMatrix 4) (m M α U : ℝ) :=
  α/π * ∫ r : ℝ in Ioo 0 1, (1-r) * screening G (M^2) U α (m^2*transfer r)

private def termAt (m d r : ℝ) := (1-r)/3 * vpLog (m^2/d*transfer r)

private theorem termAt_int (hm : 0 < m) (hd : 0 < d) :
    IntegrableOn (termAt m d) (Ioo 0 1) ∧
      (∫ r : ℝ in Ioo 0 1, termAt m d r) = lepton (m^2/d) :=
  ⟨(spectral_log (by positivity : 0 < m^2/d)).1, (spectral_log (by positivity : 0 < m^2/d)).2.symm⟩

/-- Exact relation before removing the two heavy fermions. -/
theorem folded_value (hm : 0 < m) (hM : 0 < M) (h : OnShellModes C M)
    (hU : 0 ≤ U) (α : ℝ) :
    foldedBubble (gammaOf C) m M α U = (α/π)^2 * twice (fun d => lepton (m^2/d)) (M^2) U := by
  have x := (onShellModes_iff hM.ne').mp h
  have e (r : ℝ) (hr : r ∈ Ioo 0 1) :
      (1-r) * screening (gammaOf C) (M^2) U α (m^2*transfer r) =
        α/π * (termAt m (M^2) r - 2*termAt m (M^2+U) r + termAt m (M^2+2*U) r) := by
    rw [screening_eq x hM.ne' (sq_pos_of_pos hM) hU α (mul_pos (sq_pos_of_pos hm)
      (transfer_pos hr)), twice]
    unfold termAt
    simp only [div_mul_eq_mul_div]
    ring
  obtain ⟨i,ei⟩ := termAt_int hm (sq_pos_of_pos hM)
  obtain ⟨j,ej⟩ := termAt_int hm (show 0 < M^2+U by positivity)
  obtain ⟨k,ek⟩ := termAt_int hm (show 0 < M^2+2*U by positivity)
  rw [foldedBubble, setIntegral_congr_fun measurableSet_Ioo e, integral_const_mul,
    integral_add (f := fun r => termAt m (M^2) r - 2*termAt m (M^2+U) r)
      (Integrable.sub i (j.const_mul 2)) k, integral_sub i (j.const_mul 2),
    integral_const_mul, ei, ej, ek, twice, sq (α/π), mul_assoc]

private theorem lepton_zero {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (hf : Tendsto f l (𝓝 0)) (hp : ∀ᶠ i in l, 0 < f i) :
    Tendsto (fun i => lepton (f i)) l (𝓝 0) := by
  have h := hf.div_const 45
  rw [zero_div] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [hp] with i hi
    rw [lepton_reduced hi]
    refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun z hz => ?_)
    exact mul_nonneg (numerator_pos hz).le (Hadronic.weight_range
      (mul_nonneg hi.le (inverse_range hz).1.le)).1
  · filter_upwards [hp, hf.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))]
      with i hi hu
    exact (below_leading hi hu.le).le

/-- Removing the regulator after the spacelike integration. -/
theorem folded_limit (hm : 0 < m) (hM : 0 < M) (h : OnShellModes C M) (α : ℝ) :
    Tendsto (foldedBubble (gammaOf C) m M α) atTop (𝓝 ((α/π)^2 * lepton ((m/M)^2))) := by
  have t (c : ℝ) (hc : 0 < c) :
      Tendsto (fun U => lepton (m^2/(M^2+c*U))) atTop (𝓝 0) := by
    apply lepton_zero
    · exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _
        (tendsto_id.const_mul_atTop hc))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    positivity
  have a := t 1 one_pos
  simp only [one_mul] at a
  have b := (((tendsto_const_nhds (x := lepton (m^2/M^2))).sub
    (a.const_mul 2)).add (t 2 zero_lt_two)).const_mul ((α/π)^2)
  rw [mul_zero, sub_zero, add_zero, ← div_pow] at b
  apply b.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with U hU
  rw [folded_value hm hM h hU α, div_pow m M, twice]

/-- Equality of the two independent regulated limits, with a unique
value. The coupling and the two lepton masses are physical inputs. -/
theorem insertion_iff (hm : 0 < m) (hM : 0 < M) (hα : 0 ≤ α)
    {A : ℝ → ℝ} (uv : Tendsto A (𝓝[>] 0) atTop) (a : ℝ) :
    (Tendsto (foldedBubble γhatUp m M α) atTop (𝓝 a) ∧
      Tendsto (fun b => Causal.leptonVertex γhatUp m M α (A b) (breit m (-b)) (breit m b))
        (𝓝[>] 0) (𝓝 a)) ↔ a = (α/π)^2 * lepton ((m/M)^2) := by
  have t := folded_limit hm hM ((onShellModes_iff hM.ne').mpr (standard_relativistic M)) α
  rw [gammaOf_standard] at t
  rw [Causal.causal_lepton_iff hm hM hα uv]
  exact ⟨And.right,fun e => ⟨e.symm ▸ t,e⟩⟩

/-- Both one-insertion formulas give the same shift for a virtual
muon, uniformly over the two independent input intervals. The upper
and lower endpoints are in units of 10⁻¹². -/
theorem muon_both {R : ℝ} (hm : 0 < m) (hM : 0 < M)
    (h : m / M ∈ Icc (0.00483633159 : ℝ) 0.00483633181)
    (hr : R ∈ Icc (137.035999195 : ℝ) 137.035999217) :
    ∃ a : ℝ, 10 ^ 12 * a ∈ Icc 2.80424483 2.80424511 ∧
      Tendsto (foldedBubble γhatUp m M (1/R)) atTop (𝓝 a) ∧
      ∀ A : ℝ → ℝ, Tendsto A (𝓝[>] 0) atTop →
        Tendsto (fun b => Causal.leptonVertex γhatUp m M (1/R) (A b)
          (breit m (-b)) (breit m b)) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨a,ha,j⟩ := Causal.causal_muon hm hM h hr
  have p : 0 ≤ 1/R := one_div_nonneg.mpr (by linarith [hr.1])
  have uv : Tendsto (fun b : ℝ => b⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have e := (Causal.causal_lepton_iff hm hM p uv a).mp ((j _ uv a).mpr rfl)
  exact ⟨a,ha,((insertion_iff hm hM p uv a).mpr e).1,fun A t => (j A t a).mpr rfl⟩

end Zitter.Polarization
