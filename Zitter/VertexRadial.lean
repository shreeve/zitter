/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.VertexParameters

/-!
# Radial integration of the magnetic vertex

At spacelike transfer we project before integrating. The starting rule is the
four-dimensional one-loop QED vertex in Feynman gauge after Wick rotation,
with d⁴l/(2π)⁴ = π² u du/(2π)⁴ after angular averaging. The overall minus sign
includes the rotated three propagators. No Pauli coefficient is an input.
-/

noncomputable section
namespace Zitter.Vertex

variable {n : ℕ} {C : Fin 4 → SpinMatrix n} {m : ℝ} {p k : Spacetime}
open Real Set Filter Topology MeasureTheory

private lemma radial_limit {d : ℝ} (hd : 0 < d) :
    Tendsto (fun u : ℝ => (u / (u + d))^2 / (2*d)) atTop (𝓝 (1 / (2*d))) := by
  have t : Tendsto (fun u : ℝ => u + d) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have a : Tendsto (fun u : ℝ => u / (u + d)) atTop (𝓝 1) := by
    have b := ((tendsto_const_nhds (x := d)).div_atTop t).const_sub 1
    rw [sub_zero] at b
    refine b.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    field_simp
    ring
  simpa using (a.pow 2).div_const (2*d)

/-- The full improper radial integral exists. The proof uses a nonnegative
derivative, so a divergent integral cannot default to zero. -/
theorem vertex_radial {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun u : ℝ => u / (u+d)^3) (Ioi 0) ∧
    (∫ u : ℝ in Ioi 0, u / (u+d)^3) = 1 / (2*d) := by
  have diff (u : ℝ) (hu : u ∈ Ici (0 : ℝ)) :
      HasDerivAt (fun z : ℝ => (z / (z+d))^2 / (2*d)) (u / (u+d)^3) u := by
    have n : u + d ≠ 0 := (add_pos_of_nonneg_of_pos hu hd).ne'
    have dx := hasDerivAt_id' u
    convert ((dx.div (dx.add_const d) n).pow 2).div_const (2*d) using 1
    simp only [Pi.div_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  have pos (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) : 0 ≤ u / (u+d)^3 := by
    have h : 0 < u := hu
    positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' diff pos (radial_limit hd), ?_⟩
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg' diff pos (radial_limit hd)

/-- Pauli response obtained by the trace of the original vertex numerator
with the combined denominators. Input e2 is the squared coupling e².
w is the squared vector mass, zero for the photon. -/
def vertexIntegral (A : Fin 4 → SpinMatrix n) (m e2 w : ℝ) (p k : Spacetime) : ℝ :=
  -(e2 * π^2) / (2 * π)^4 *
    ∫ v : ℝ in 0..1, ∫ r : ℝ in 0..1, ∫ u : ℝ in Ioi 0,
      (2 * r * pauliRead A m p k (fun i => shell A m p k
        (averaged A m p k (r*v) (r*(1-v)) u i))) *
      (u / (u + offset m (Q (k-p)) w (r*v) (r*(1-v)))^3)

/-- The residual Feynman-parameter kernel. No charge factor is included. -/
def vectorKernel (m t w v r : ℝ) : ℝ :=
  m^2 * r^2 * (1-r) / (r^2 * (m^2 - t*v*(1-v)) + (1-r)*w)

theorem offset_square (m t w r v : ℝ) :
    offset m t w (r*v) (r*(1-v)) = r^2 * (m^2 - t*v*(1-v)) + (1-r)*w := by
  unfold offset
  ring

theorem offset_pos {t w v r : ℝ} (hm : m ≠ 0) (ht : t ≤ 0) (hw : 0 ≤ w)
    (hv : v ∈ Icc (0 : ℝ) 1) (hr : r ∈ Ioc (0 : ℝ) 1) :
    0 < r^2 * (m^2 - t*v*(1-v)) + (1-r)*w := by
  have a := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ht hv.1)
    (sub_nonneg.mpr hv.2)
  have b : 0 < m^2 - t*v*(1-v) := sub_pos.mpr (a.trans_lt (sq_pos_of_ne_zero hm))
  exact add_pos_of_pos_of_nonneg (mul_pos (sq_pos_of_pos hr.1) b)
    (mul_nonneg (sub_nonneg.mpr hr.2) hw)

variable (h : Relativistic C m) (hm : m ≠ 0) (hp : Q p = m ^ 2) (hk : Q k = m ^ 2)
local notation "G" => gammaOf C
local notation "S" => shell (gammaOf C) m p k
include h hm hp hk

/-- The magnetic response in any representation reduces to two scalar parameters.
The endpoint r = 0 is excluded only on a set of measure zero. -/
theorem vertex_kernel (hn : 0 < n) (ht : Q (k - p) < 0) (e2 : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    vertexIntegral G m e2 w p k =
      e2 / (4 * π^2) * ∫ v : ℝ in 0..1, ∫ r : ℝ in 0..1, vectorKernel m (Q (k-p)) w v r := by
  have eq (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      (∫ u : ℝ in Ioi 0,
       (2 * r * pauliRead G m p k (fun i => S (averaged G m p k (r*v) (r*(1-v)) u i))) *
       (u / (u + offset m (Q (k-p)) w (r*v) (r*(1-v)))^3)) =
        (-4) * vectorKernel m (Q (k-p)) w v r := by
    have hd := offset_pos hm ht.le hw hv (show r ∈ Ioc (0 : ℝ) 1 from ⟨hr.1, hr.2.le⟩)
    simp only [loop_pauli h hm hp hk hn ht, offset_square, integral_const_mul,
      (vertex_radial hd).2, vectorKernel]
    field_simp
    ring
  have factor : e2 / (4 * π^2) = -(e2 * π^2) / (2 * π)^4 * (-4) := by
    have nz := Real.pi_pos
    field_simp
    ring
  rw [vertexIntegral, factor, mul_assoc]
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le zero_le_one] at hv
  dsimp only
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr_Ioo_of_le zero_le_one (fun r hr => eq v hv r hr)

end Zitter.Vertex
