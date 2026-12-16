/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.CausalCutoff
import Zitter.VectorSpectrum
import Zitter.VectorOptimal
import Zitter.MagneticReadout

/-!
# The Pauli moment directly from the real-time vertex

Take the +iε boundary value first. Then the heavy regulator can be
removed jointly with the static limit and the light mass limit. The
bound on the heavy contribution holds at every spacelike transfer.
-/

noncomputable section
namespace Zitter.Causal
open Vertex VectorMoment Real Set Filter Topology

variable {n : ℕ} {C : Fin 4 → SpinMatrix n} {m α w U : ℝ} {p k : Spacetime}

/-- Feynman boundary value, with squared masses w and w+U in units of
m². Existence of the limit in the physical domain is proved separately. -/
def boundary (G : Fin 4 → SpinMatrix n) (m α w U : ℝ) (p k : Spacetime) :=
  limUnder (𝓝[>] 0) (fun ε => amplitude G m (4*π*α) (w*m^2) ((w+U)*m^2) ε p k)

theorem boundary_eq (h : Relativistic C m) (hm : 0 < m) (hp : Q p = m ^ 2)
    (hk : Q k = m ^ 2) (hn : 0 < n) (ht : Q (k - p) < 0)
    (hα : 0 ≤ α) (hw : 0 < w) (hU : 0 ≤ U) :
    boundary (gammaOf C) m α w U p k =
      vertexIntegral (gammaOf C) m (4*π*α) (w*m^2) p k -
      vertexIntegral (gammaOf C) m (4*π*α) ((w+U)*m^2) p k :=
  (feynman_vertex h hm hp hk hn ht (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hU) (sq_nonneg m))).limUnder_eq

/-- Absolute and transfer-uniform error from the heavy copy, expressed
in terms of the dimensionless difference U of squared masses. -/
theorem regulator_error (h : Relativistic C m) (hm : 0 < m) (hp : Q p = m ^ 2)
    (hk : Q k = m ^ 2) (hn : 0 < n) (ht : Q (k - p) < 0)
    (hα : 0 ≤ α) (hw : 0 < w) (hU : 0 ≤ U) :
    vertexIntegral (gammaOf C) m (4*π*α) (w*m^2) p k - boundary (gammaOf C) m α w U p k ∈
      Icc 0 (α/(2*π) * exchange (2/3) U) := by
  rw [boundary_eq h hm hp hk hn ht hα hw hU, sub_sub_cancel]
  have z := add_nonneg hw.le hU
  have s := spacelike_band h hm hp hk hn ht z hα
  constructor
  · exact le_trans (mul_nonneg (photon_nonneg (div_nonneg (neg_nonneg.mpr ht.le) (sq_nonneg m)))
      (mul_nonneg (by positivity) (moment_nonneg z))) s.1
  · apply s.2.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (one_probe z).2.trans
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

private theorem error_zero (α : ℝ) :
    Tendsto (fun U => α/(2*π) * exchange (2/3) U) atTop (𝓝 0) := by
  have a : Tendsto (fun U : ℝ => 2/3 + U) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have h := (tendsto_const_nhds (x := (2/3 : ℝ))).div_atTop a
  simpa only [mul_zero, exchange] using h.const_mul (α/(2*π))

/-- The order-e² Pauli term for any limiting vector mass. The propagators
in the definition of the amplitude have real loop energy. -/
theorem causal_moment {ι : Type*} {l : Filter ι} {P K : ι → Spacetime} {w U : ι → ℝ} {s : ℝ}
    (hn : 0 < n) (hm : 0 < m) (modes : OnShellModes C m) (hα : 0 ≤ α)
    (legs : ∀ᶠ i in l, Q (P i) = m ^ 2 ∧ Q (K i) = m ^ 2 ∧ Q (K i - P i) < 0)
    (soft : Tendsto (fun i => Q (K i - P i)) l (𝓝 0))
    (hs : 0 ≤ s) (pos : ∀ᶠ i in l, 0 < w i) (mass : Tendsto w l (𝓝 s))
    (uv : Tendsto U l atTop) :
    Tendsto (fun i => boundary (gammaOf C) m α (w i) (U i) (P i) (K i)) l
      (𝓝 (α/(2*π)*moment s)) := by
  have u := vector_limit hn hm modes legs soft hs (pos.mono fun _ hi => hi.le) mass α
  have d := u.sub ((error_zero α).comp uv)
  rw [sub_zero] at d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' d u ?_ ?_
  · filter_upwards [legs, pos, uv.eventually (eventually_ge_atTop 0)] with i e w0 u0
    exact sub_le_comm.mp (regulator_error ((onShellModes_iff hm.ne').mp modes) hm e.1 e.2.1 hn
      e.2.2 hα w0 u0).2
  · filter_upwards [legs, pos, uv.eventually (eventually_ge_atTop 0)] with i e w0 u0
    exact sub_nonneg.mp (regulator_error ((onShellModes_iff hm.ne').mp modes) hm e.1 e.2.1 hn
      e.2.2 hα w0 u0).1

/-- Schwinger's anomaly, with an explicit nondegenerate path. For each
b>0 the photon mass is b, the heavy mass squared is b²+m⁴/b², and the
spacelike transfer is -4b². An incorrect coefficient cannot satisfy it. -/
theorem schwinger_causal (hm : 0 < m) (hα : 0 ≤ α) (a : ℝ) :
    Tendsto (fun b => boundary γhatUp m α (b^2/m^2) (m^2/b^2)
      (breit m (-b)) (breit m b)) (𝓝[>] 0) (𝓝 a) ↔ a = α/(2*π) := by
  have h : Tendsto (fun b => boundary γhatUp m α (b^2/m^2) (m^2/b^2)
      (breit m (-b)) (breit m b)) (𝓝[>] 0) (𝓝 (α/(2*π))) := by
    have t : Tendsto (fun b : ℝ => b) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id (x := (0 : ℝ)))
    rw [← gammaOf_standard, ← mul_one (α/(2*π)), ← moment_zero]
    apply causal_moment (P := fun b => breit m (-b)) (K := breit m) (by decide) hm
      ((onShellModes_iff hm.ne').mpr (standard_relativistic m)) hα
    · filter_upwards [self_mem_nhdsWithin] with b hb
      have p : 0 < b := hb
      refine ⟨breit_shell m (-b), breit_shell m b, ?_⟩
      rw [breit_transfer]
      exact mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos p)
    · simp only [breit_transfer]
      simpa using (t.pow 2).const_mul (-4 : ℝ)
    · exact le_rfl
    · filter_upwards [self_mem_nhdsWithin] with b hb
      have p : 0 < b := hb
      positivity
    · simpa using (t.pow 2).div_const (m^2)
    · simp_rw [div_eq_mul_inv, ← inv_pow]
      exact (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide) |>.comp
        tendsto_inv_nhdsGT_zero).const_mul_atTop (sq_pos_of_pos hm)
  exact ⟨fun t => tendsto_nhds_unique t h, fun e => e.symm ▸ h⟩

/-- The spin response with charge normalized to unity at zero transfer.
This is the one-loop prediction for g/2. -/
theorem causal_spin (hm : 0 < m) (hα : 0 ≤ α) {F : ℝ → ℝ}
    (charge : Tendsto F (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun b : ℝ => spinResponse m b (F b)
      (boundary γhatUp m α (b^2/m^2) (m^2/b^2) (breit m (-b)) (breit m b)))
      (𝓝[>] 0) (𝓝 (1 + α/(2*π))) := by
  refine (charge.add ((schwinger_causal hm hα _).mpr rfl)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact (spin_response hm (show 0 < b from hb) _ _).symm

end Zitter.Causal
