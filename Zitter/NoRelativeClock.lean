/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.FreePatch
import Zitter.RootRigidity

/-!
# No rigid relative rate on a charged finite slice

The open interval may be arbitrarily short. Neither the mass
nor the sign of the charge matters. The common shift is arbitrary
at each point. Only one spatial integral is required, and even
the endpoints are allowed for that integral.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

private abbrev β₀ := CorrelationCircle.B
variable {c d b : ℝ}
variable {x : Spacetime}
variable {t r : ℝ} {y : Space}
private abbrev plus := CorrelationCircle.P
private abbrev minus : M := 1 - CorrelationCircle.P
open Real

private theorem slice_two (t : ℝ) : ContDiff ℝ 2 (slice t) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_apply ℝ (fun _ => ℝ) (0 : Fin 3)
  · exact contDiff_apply ℝ (fun _ => ℝ) (1 : Fin 3)
  · exact contDiff_apply ℝ (fun _ => ℝ) (2 : Fin 3)

private theorem root_integrable (hψ : ContDiff ℝ 2 ψ)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0)) :
    Integrable (fun y => √(upperWeight (ψ (slice t y)) * lowerWeight (ψ (slice t y)))) := by
  have c := (((upper_smooth hψ).mul (lower_smooth hψ)).continuous.comp (smooth_slice t).continuous)
  apply hi.mono' c.sqrt.aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_of_nonneg (by positivity)]
  have a : 0 ≤ upperWeight (ψ (slice t y)) := upper_nonnegative _
  have b : 0 ≤ lowerWeight (ψ (slice t y)) := density_nonneg _
  rw [← (sector_weights _).1]
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg a b, by simp only [Function.comp_apply]; nlinarith⟩

/-- In any prescribed potential a finite wave with orthogonal halves
and rigid nonzero relative rate has only one sector at each point. -/
theorem orthogonal_product_zero (eq : DiracMatrixA m 1 q a ψ)
    (hψ : ContDiff ℝ 2 ψ)
    (hd : d ≠ 0)
    (rate : ∀ y : Spacetime, y 0 ∈ Ioo 0 P → ∃ c : ℝ,
      kineticColumn q a ψ 0 y = c • ψ y + d • β₀.mulVec (ψ y))
    (orth : ∀ z : Spacetime, z 0 ∈ Ioo 0 P → sectorOverlap (ψ z) = 0)
    (ht : t ∈ Ioo 0 P)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0)) (y : Space) :
    upperWeight (ψ (slice t y)) * lowerWeight (ψ (slice t y)) = 0 := by
  let F z := upperWeight (ψ (slice t z)) * lowerWeight (ψ (slice t z))
  have h : ContDiff ℝ 2 F := ((upper_smooth hψ).mul (lower_smooth hψ)).comp (slice_two t)
  have hn (z) : 0 ≤ F z := mul_nonneg (upper_nonnegative _) (density_nonneg _)
  apply no_integrable_root h hn (root_integrable hψ hi) _ y
  intro z hz
  obtain ⟨u,v⟩ := mul_ne_zero_iff.mp hz
  obtain ⟨χ,hχ,w⟩ :=
    orthogonal_free_patch (x := slice t z) eq hψ hd rate orth ht u v
  have e := free_density_laplacian hχ (t := t) (y := z) (w.mono fun _ e => e.1)
  have d := (smooth_current_order 2 0).comp (hχ.comp (slice_two t))
  refine ⟨fun k => waveCurrent (χ (slice t k)) 0, d, ?_, density_nonneg _, ?_⟩
  · filter_upwards [((smooth_slice t).continuous.tendsto z).eventually w] with k hk
    exact hk.2.symm
  rw [e]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => density_nonneg _)

/-- On a finite slice the two sectors cannot both be nonzero
at any point under the rigid relative rate assumption. -/
theorem clock_product_zero (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hq : q ≠ 0)
    (hd : d ≠ 0)
    (rate : ∀ y : Spacetime, y 0 ∈ Ioo 0 P → ∃ c : ℝ,
      kineticColumn q a ψ 0 y = c • ψ y + d • β₀.mulVec (ψ y))
    (ht : t ∈ Ioo 0 P)
    (hi : Integrable (fun y => waveCurrent (ψ (slice t y)) 0)) (y : Space) :
    upperWeight (ψ (slice t y)) * lowerWeight (ψ (slice t y)) = 0 := by
  refine orthogonal_product_zero eq hψ hd rate ?_ ht hi y
  intro z hz
  have b := relative_clock_orthogonal eq src ha hψ hq hd rate hz (fun i => z i.succ)
  rwa [slice_space] at b

theorem pure_upper {u : Col} (e : lowerWeight u = 0) : β₀.mulVec u = (1:ℝ) • u := by
  have h : minus.mulVec u = 0 := density_zero e
  unfold minus CorrelationCircle.P at h
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
    Matrix.one_mulVec] at h
  linear_combination (norm := module) (-2:ℝ) • h

theorem pure_lower {u : Col} (e : upperWeight u = 0) : β₀.mulVec u = (-1:ℝ) • u := by
  have h : plus.mulVec u = 0 := density_zero ((upper_projection _).symm.trans e)
  unfold plus CorrelationCircle.P at h
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec] at h
  linear_combination (norm := module) (2:ℝ) • h

/-- A charged solution supported locally on the union of the two
β eigenspaces is zero there. At nonzero density continuity would
force the same eigenspace on a neighborhood. -/
theorem pure_patch_zero (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hq : q ≠ 0)
    (h : ∀ᶠ z in 𝓝 x, upperWeight (ψ z) * lowerWeight (ψ z) = 0) : ψ x = 0 := by
  have w (b : ℝ) (p : ∀ᶠ z in 𝓝 x, β₀.mulVec (ψ z) = b • ψ z) : ψ x = 0 := by
    apply density_zero
    apply zero_shift_local (d := m) eq src ha hψ hq
    filter_upwards [p.eventually_nhds] with z hz
    exact pure_kinetic_time eq (hψ.differentiable (by decide)) hz
  by_cases a : upperWeight (ψ x) = 0
  · by_cases b : lowerWeight (ψ x) = 0
    · apply density_zero
      rw [← (sector_weights _).1, a, b, zero_add]
    apply w (-1)
    filter_upwards [h, (lower_smooth hψ).continuous.continuousAt.eventually_ne b] with z hz nz
    exact pure_lower ((mul_eq_zero.mp hz).resolve_right nz)
  apply w 1
  filter_upwards [h, (upper_smooth hψ).continuous.continuousAt.eventually_ne a] with z hz nz
  exact pure_upper ((mul_eq_zero.mp hz).resolve_left nz)

/-- The density is static up to the endpoints, even if the clock
law is only assumed on the open slab. -/
theorem clock_closed_density (hψ : ContDiff ℝ 1 ψ)
    (rate : ∀ y : Spacetime, y 0 ∈ Ioo 0 P → ∃ c : ℝ,
      kineticColumn q a ψ 0 y = c • ψ y + d • β₀.mulVec (ψ y))
    (ht : t ∈ Ioo 0 P) (hr : r ∈ Icc 0 P) (y : Space) :
    waveCurrent (ψ (slice t y)) 0 = waveCurrent (ψ (slice r y)) 0 := by
  have h : EqOn (fun _ : ℝ => waveCurrent (ψ (slice t y)) 0)
      (fun s => waveCurrent (ψ (slice s y)) 0) (Ioo 0 P) :=
    fun _ hs => clock_density_fixed hψ rate ht hs y
  have c : Continuous (fun s => waveCurrent (ψ (slice s y)) 0) :=
    continuous_iff_continuousAt.mpr fun r =>
      (slice_time (((smooth_current 0).comp hψ).differentiable one_ne_zero) r y).continuousAt
  have e := h.closure continuous_const c
  rw [closure_Ioo (lt_trans ht.1 ht.2).ne] at e
  exact e hr

/-- A smooth Maxwell–Dirac solution with nonzero charge parameter
and rigid nonzero relative rate vanishes throughout the closed slab
if its number density is integrable on even one slice. -/
theorem relative_clock_vacuum (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hq : q ≠ 0)
    (hd : d ≠ 0) (hP : 0 < P)
    (rate : ∀ y : Spacetime, y 0 ∈ Ioo 0 P → ∃ c : ℝ,
      kineticColumn q a ψ 0 y = c • ψ y + d • β₀.mulVec (ψ y))
    (hr : r ∈ Icc 0 P) (hi : Integrable (fun y => waveCurrent (ψ (slice r y)) 0))
    (ht : t ∈ Icc 0 P) (y : Space) :
    ψ (slice t y) = 0 := by
  have diff : ContDiff ℝ 1 ψ := hψ.of_le (by decide)
  have zero (s : ℝ) (hs : s ∈ Ioo 0 P) (v : Space) :
      upperWeight (ψ (slice s v)) * lowerWeight (ψ (slice s v)) = 0 := by
    apply clock_product_zero eq src ha hψ hq hd rate hs _ v
    simp_rw [clock_closed_density diff rate hs hr]
    exact hi
  have hm : P/2 ∈ Ioo 0 P := ⟨half_pos hP, half_lt_self hP⟩
  have w : ψ (slice (P/2) y) = 0 := by
    apply pure_patch_zero eq src ha hψ hq
    have c : Continuous (fun x : Spacetime => x 0) := continuous_apply _
    have a : ∀ᶠ z in 𝓝 (slice (P/2) y), z 0 ∈ Ioo 0 P :=
      c.continuousAt (isOpen_Ioo.mem_nhds hm)
    filter_upwards [a] with z hz
    have e := zero (z 0) hz (fun i => z i.succ)
    rwa [slice_space] at e
  apply density_zero
  rw [← clock_closed_density diff rate hm ht, w]
  simp [waveCurrent]

/-- No nonzero rigid relative rate, including 2m for m nonzero.
The real common rate may vary arbitrarily over space-time. A single
nonzero charge integral suffices since it enforces integrability.
There are no stress, field energy, recurrence or size assumptions. -/
theorem no_relative_clock (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hq : q ≠ 0)
    (hd : d ≠ 0) (hP : 0 < P)
    (hr : r ∈ Icc 0 P) (charge : chargeAt ψ r ≠ 0) :
    ¬ ∀ y : Spacetime, y 0 ∈ Ioo 0 P → ∃ c : ℝ,
      kineticColumn q a ψ 0 y = c • ψ y + d • β₀.mulVec (ψ y) := by
  intro rate
  have e := profile_charge ψ r
  have hi := Integrable.of_integral_ne_zero (e.trans_ne charge)
  apply charge
  rw [← e]
  simp [profile, relative_clock_vacuum eq src ha hψ hq hd hP rate hr hi hr, waveCurrent]

end Zitter.SelfField
