/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.CurrentTravel

/-!
# A cube containing at least half the charge

Choose an initial radius by integrability, then enlarge it by a
constant times the integrated spatial current. One cube then works
simultaneously throughout the interval. No moment weight is required.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

private theorem initial_radius (χ : ContDiffBump (0 : Space))
    (charge : chargeAt ψ 0 = 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ r : ℝ, A ≤ r →
      3 / 4 ≤ ∫ x, χ (r⁻¹ • x) * waveCurrent (profile ψ (0, x)) 0 := by
  have n := (profile_charge ψ 0).trans charge
  have hi : Integrable (fun x => waveCurrent (profile ψ (0, x)) 0) :=
    Integrable.of_integral_ne_zero (n.trans_ne one_ne_zero)
  have h := (bump_limit χ hi).comp (tendsto_inv_atTop_zero : Tendsto Inv.inv atTop (𝓝 (0:ℝ)))
  rw [n] at h
  obtain ⟨A, ha⟩ := eventually_atTop.1 (h.eventually
    (lt_mem_nhds (by norm_num : (3:ℝ)/4 < 1)))
  exact ⟨max A 1, lt_max_of_lt_right one_pos, fun r hr => (ha r (le_max_left A 1 |>.trans hr)).le⟩

private theorem gradient_budget (χ : ContDiffBump (0 : Space)) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ x k, ‖pd (fun y => χ (r⁻¹ • y)) k x‖ ≤ C / r := by
  have bounds (k : Fin 3) : ∃ b : ℝ, ∀ x, ‖pd χ k x‖ ≤ b :=
    (hasCompactSupport_pd χ.hasCompactSupport k).exists_bound_of_continuous
      (continuous_pd χ.contDiff k)
  choose b hb using bounds
  let C := 1 + ∑ k, b k
  have pos (k) : 0 ≤ b k := (norm_nonneg _).trans (hb k 0)
  refine ⟨C, add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => pos i), ?_⟩
  intro r hr x k
  have d : pd (fun y => χ (r⁻¹ • y)) k x = r⁻¹ * pd χ k (r⁻¹ • x) := by
    simpa only [sub_zero] using scaled_pd χ.contDiff r⁻¹ 0 x k
  rw [d, norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
    div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr hr).le
  have e : b k ≤ ∑ i, b i := Finset.single_le_sum (fun i _ => pos i) (Finset.mem_univ k)
  exact (hb k _).trans (e.trans (le_add_of_nonneg_left zero_le_one))

private theorem test_charge (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 1 ψ)
    (charge : ∀ t, chargeAt ψ t = 1) (hp : 0 < P)
    {C r : ℝ} (hc : 0 < C) (hr : 0 < r) (size : 12 * C * travel ψ P ≤ r)
    {f : Space → ℝ} (hf : ContDiff ℝ 1 f) (cp : HasCompactSupport f)
    (grad : ∀ x k, ‖pd f k x‖ ≤ C / r)
    (initial : 3 / 4 ≤ ∫ x, f x * waveCurrent (profile ψ (0, x)) 0)
    (t : ℝ) (ht : t ∈ Ioc 0 P) : 1 / 2 ≤ ∫ x, f x * waveCurrent (profile ψ (t, x)) 0 := by
  have h := transport_bound eq hψ charge hp ht.1.le ht.2 hf cp (by positivity) grad
  have b : 3*(C / r) * travel ψ P ≤ 1/4 := by
    field_simp
    linarith
  linarith [(abs_le.mp (h.trans b)).1]

private theorem box_average (hψ : Continuous ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hp : 0 < P) {R : ℝ} {f : Space → ℝ} (hf : Continuous f)
    (hn : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ 1) (out : ∀ x, R < ‖x‖ → f x = 0)
    (test : ∀ t ∈ Ioc 0 P, 1 / 2 ≤ ∫ x, f x * waveCurrent (profile ψ (t, x)) 0) :
    1 / 2 ≤ (∫ z in {z : ℝ × Space | ‖z.2‖ ≤ R}, waveCurrent (profile ψ z) 0 ∂slab P) / P := by
  let S := {z : ℝ × Space | ‖z.2‖ ≤ R}
  have ms : MeasurableSet S := measurableSet_le measurable_snd.norm measurable_const
  have hi := (slab_charge hψ charge hp).1
  have h : Integrable (fun z => f z.2 * waveCurrent (profile ψ z) 0) (slab P) := by
    apply hi.bdd_mul (hf.comp continuous_snd).aestronglyMeasurable (c := 1)
    exact Eventually.of_forall fun z => (Real.norm_eq_abs _).trans_le
      ((abs_of_nonneg (hn z.2)).trans_le (hb z.2))
  rw [le_div_iff₀ hp, ← integral_indicator ms]
  refine le_trans ?_ (integral_mono h (hi.indicator ms) ?_)
  · rw [integral_prod _ h]
    have ic : Integrable (fun _ : ℝ => (1:ℝ)/2) (volume.restrict (Ioc 0 P)) := integrable_const _
    refine le_trans ?_ (integral_mono_ae ic h.integral_prod_left ?_)
    · rw [← intervalIntegral.integral_of_le hp.le, intervalIntegral.integral_const]
      simp only [sub_zero, smul_eq_mul, mul_comm P, le_refl]
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact test t ht
  · intro z
    by_cases e : z ∈ S
    · rw [indicator_of_mem e]
      exact mul_le_of_le_one_left (density_nonneg _) (hb z.2)
    · simp only [le_refl, indicator_of_notMem e, out z.2 (lt_of_not_ge e), zero_mul]

theorem travel_nonneg (ψ : Spinor) (P : ℝ) : 0 ≤ travel ψ P :=
  integral_nonneg fun _ => norm_nonneg _

/-- A single test supported in a cube of half-width A + C J(P)
counts at least half of the charge at every time in (0,P]. -/
theorem transport_test (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 1 ψ)
    (charge : ∀ t, chargeAt ψ t = 1) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ P : ℝ, 0 < P →
    ∃ f : Space → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x) ∧ (∀ x, f x ≤ 1) ∧
      (∀ x, A + C * travel ψ P < ‖x‖ → f x = 0) ∧
      ∀ t ∈ Ioc 0 P, 1 / 2 ≤ ∫ x, f x * waveCurrent (profile ψ (t, x)) 0 := by
  let χ : ContDiffBump (0 : Space) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨A, ha, init⟩ := initial_radius χ (charge 0)
  obtain ⟨C, hc, grad⟩ := gradient_budget χ
  refine ⟨2*A, 24*C, by positivity, by positivity, ?_⟩
  intro P hp
  let r := A + 12*C*travel ψ P
  have ar : A ≤ r := le_add_of_nonneg_right (mul_nonneg (by positivity) (travel_nonneg _ _))
  have hr := ha.trans_le ar
  let f (x : Space) := χ (r⁻¹ • x)
  have hf : ContDiff ℝ 1 f := χ.contDiff.comp (by fun_prop : ContDiff ℝ 1
    (fun x : Space => r⁻¹ • x))
  have cp : HasCompactSupport f := χ.hasCompactSupport.comp_smul (inv_ne_zero hr.ne')
  refine ⟨f, hf.continuous, fun _ => χ.nonneg, fun _ => χ.le_one, ?_, ?_⟩
  · intro x hx
    apply χ.zero_of_le_dist
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      le_inv_mul_iff₀ hr]
    change r * 2 ≤ _
    unfold r
    linarith
  · exact test_charge eq hψ charge hp hc hr (le_add_of_nonneg_left ha.le) hf cp
      (grad r hr) (init r ar)

/-- A single cube of half-width A + C J(P) contains at least half
the time-averaged charge. Only the Dirac equation is needed.
The initial radius A can depend on the normalized wave. -/
theorem transport_radius (eq : DiracMatrixA m 1 q a ψ) (hψ : ContDiff ℝ 1 ψ)
    (charge : ∀ t, chargeAt ψ t = 1) :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ P : ℝ, 0 < P →
    1 / 2 ≤ (∫ z in {z : ℝ × Space | ‖z.2‖ ≤ A + C * travel ψ P},
      waveCurrent (profile ψ z) 0 ∂slab P) / P := by
  obtain ⟨A, C, ha, hc, h⟩ := transport_test eq hψ charge
  refine ⟨A, C, ha, hc, fun P hp => ?_⟩
  obtain ⟨f, hf, hn, hb, out, test⟩ := h P hp
  exact box_average hψ.continuous charge hp hf hn hb out test

end Zitter.SelfField
