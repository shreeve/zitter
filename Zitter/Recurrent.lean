/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Laue

/-!
# A virial test allowing fields of infinite spatial extent

A Coulomb tail gives integrable stress but can have an infinite first
moment. Test momentum conservation on R sin(xᵢ/R) and take the limit on
its bounded derivative. Only the momentum density must return. No time
harmonic ansatz, compact support or positivity of the energy is needed.
-/

noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Real Filter Topology

/-- Space-time volume over a forward interval of length P. -/
abbrev slab (P : ℝ) : Measure (ℝ × Space) :=
  (volume.restrict (Ioc 0 P)).prod volume

/-- Regularity for one component of a stress tensor. This permits tails
of order |x|⁻⁴ with corresponding derivative bounds. No moment weight. -/
structure Decaying (F : ℝ → Space → ℝ) : Prop where
  smooth : ContDiff ℝ 1 (fun p : ℝ × Space => F p.1 p.2)
  space : ∀ t, Integrable (F t)
  gradient : ∀ t i, Integrable (pd (F t) i)
  bulk : ∀ P : ℝ, 0 ≤ P → Integrable (fun z => F z.1 z.2) (slab P)
  time : ∀ P : ℝ, 0 ≤ P → Integrable (fun z => dt F z.1 z.2) (slab P)

variable {P : ℝ} {T : Tensor} {F : ℝ → Space → ℝ}

theorem of_compact {K : Set Space} (h : Localized K F) (hk : IsCompact K) :
    Decaying F := by
  refine ⟨h.smooth, fun t => (h.slice t).continuous.integrable_of_hasCompactSupport
    (h.compact hk t), fun t i => (continuous_pd (h.slice t) i).integrable_of_hasCompactSupport
    (hasCompactSupport_pd (h.compact hk t) i), ?_, ?_⟩
  · intro P hp
    simpa only [uIoc_of_le hp] using integrable_slab h.continuous hk h.supp 0 P
  · intro P hp
    simpa only [uIoc_of_le hp] using integrable_slab h.continuous_dt hk
      (fun t x hx => h.dt_supp t hx) 0 P

/-- Positive total energy is compatible with this decay. A uniform
nonzero energy density fails even the spatial integrability test. -/
theorem decay_examples :
    (∃ T : Tensor, (∀ μ ν, Decaying (T μ ν)) ∧ Conserved T ∧ 0 < ∫ x, T 0 0 0 x) ∧
    ¬ Decaying (fun _ _ => 1) := by
  obtain ⟨T, K, hk, h, hc, _, _, he, _⟩ := laue_needs_traceless
  refine ⟨⟨T, fun μ ν => of_compact (h μ ν) hk, hc, he⟩, ?_⟩
  intro u
  have hi := u.space 0
  rw [integrable_const_iff] at hi
  have := hi.resolve_left one_ne_zero
  have e := measure_lt_top (volume : Measure Space) univ
  simp [Space, volume_pi] at e

private theorem Decaying.reg (h : Decaying F) : Localized univ F :=
  ⟨h.smooth, fun _ x hx => absurd (mem_univ x) hx⟩

/-- Integrate the time derivative against any bounded continuous window. -/
theorem Decaying.window (h : Decaying F) (hp : 0 ≤ P)
    (f : Space → ℝ) (hf : Continuous f) {R : ℝ} (hb : ∀ x, ‖f x‖ ≤ R) :
    (∫ t in Ioc 0 P, ∫ x, f x * dt F t x) =
      (∫ x, f x * F P x) - ∫ x, f x * F 0 x := by
  have hi : Integrable (fun z => f z.2 * dt F z.1 z.2) (slab P) :=
    (h.time P hp).bdd_mul (hf.comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun z => hb z.2)
  have ht (x : Space) : (∫ t in Ioc 0 P, f x * dt F t x) = f x * F P x - f x * F 0 x := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hp,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h.reg.hasDerivAt t x)
        ((h.reg.continuous_dt.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _),
      mul_sub]
  have hi' (t) : Integrable (fun x => f x * F t x) :=
    (h.space t).bdd_mul hf.aestronglyMeasurable (Eventually.of_forall hb)
  unfold slab at hi
  rw [← integral_prod _ hi, integral_prod_symm _ hi, ← integral_sub (hi' P) (hi' 0)]
  exact integral_congr_ae (Eventually.of_forall ht)


/-- Spatial integration by parts for a bounded test depending on one coordinate. -/
private theorem slice_test (hd : ∀ μ ν, Decaying (T μ ν)) (hc : Conserved T)
    (i : Fin 3) (j : Fin 4) (f g : Space → ℝ) (hf : Differentiable ℝ f)
    (hg : Continuous g) {R : ℝ} (hb : ∀ x, ‖f x‖ ≤ R) (hb' : ∀ x, ‖g x‖ ≤ 1)
    (der : ∀ x k, pd f k x = if k = i then g x else 0) (t : ℝ) :
    (∫ x, f x * dt (T 0 j) t x) = ∫ x, g x * T i.succ j t x := by
  have h (x : Space) : f x * dt (T 0 j) t x =
      -∑ k : Fin 3, f x * pd (T k.succ j t) k x := by
    rw [← Finset.mul_sum, ← mul_neg, show dt (T 0 j) t x =
      -∑ k : Fin 3, pd (T k.succ j t) k x by linarith [hc j t x]]
  have hi (k : Fin 3) : Integrable (fun x => f x * pd (T k.succ j t) k x) :=
    ((hd _ _).gradient t k).bdd_mul hf.continuous.aestronglyMeasurable (Eventually.of_forall hb)
  have ibp (k : Fin 3) : (∫ x, f x * pd (T k.succ j t) k x) =
      if k = i then -(∫ x, g x * T i.succ j t x) else 0 := by
    have hp : Integrable (fun x => pd f k x * T k.succ j t x) := by
      simp only [der]
      by_cases e : k = i
      · simp only [e, ite_true]
        exact ((hd _ _).space t).bdd_mul hg.aestronglyMeasurable (Eventually.of_forall hb')
      · simp [e]
    have ib := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := f) (g := T k.succ j t) (v := Pi.single k 1) hp (hi k)
      (((hd _ _).space t).bdd_mul hf.continuous.aestronglyMeasurable (Eventually.of_forall hb))
      (fun x _ => hf x) (fun x _ => ((hd _ _).reg.slice t).differentiable one_ne_zero x)
    change _ = -(∫ x, pd f k x * T k.succ j t x) at ib
    rw [show (∫ x, f x * pd (T k.succ j t) k x) = _ from ib]
    by_cases e : k = i <;> simp [der, e]
  simp_rw [h]
  rw [integral_neg, integral_finsetSum _ (fun k _ => hi k)]
  simp [ibp]

/-- The energy integral is constant, even if the energy density changes sign. -/
theorem decaying_energy (hd : ∀ μ ν, Decaying (T μ ν)) (hc : Conserved T)
    (hp : 0 ≤ P) : ∫ x, T 0 0 P x = ∫ x, T 0 0 0 x := by
  have h := (hd 0 0).window hp (fun _ => 1) continuous_const (R := 1) (by simp)
  have e := slice_test hd hc 0 0 (fun _ => 1) (fun _ => 0) (differentiable_const _)
    continuous_const (R := 1) (by simp) (by simp) (by simp [pd])
  simp only [one_mul, zero_mul, integral_zero] at e
  simp only [one_mul, e, integral_zero] at h
  linarith

/-- Exact finite-scale identity. Integrating Tⁱʲ against cos(xᵢ/R)
gives the change in the bounded sine moment of T⁰ʲ. -/
theorem sine_window (hd : ∀ μ ν, Decaying (T μ ν)) (hc : Conserved T)
    (hp : 0 ≤ P) (i : Fin 3) (j : Fin 4) {R : ℝ} (hr : 0 < R) :
    (∫ z, cos (R⁻¹ * z.2 i) * T i.succ j z.1 z.2 ∂slab P) =
      (∫ x, R * sin (R⁻¹ * x i) * T 0 j P x) -
       ∫ x, R * sin (R⁻¹ * x i) * T 0 j 0 x := by
  let f (x : Space) := R * sin (R⁻¹ * x i)
  let g (x : Space) := cos (R⁻¹ * x i)
  have hf : Differentiable ℝ f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hb (x) : ‖f x‖ ≤ R := by
    unfold f
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (abs_sin_le_one _)
  have hb' (x) : ‖g x‖ ≤ 1 := abs_cos_le_one _
  have der (x k) : pd f k x = if k = i then g x else 0 := by
    let l : Space →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have d := (((l.hasFDerivAt (x := x)).const_mul R⁻¹).sin).const_mul R
    change fderiv ℝ (fun y => R * sin (R⁻¹ * l y)) x (Pi.single k 1) = _
    rw [d.fderiv]
    by_cases e : k = i
    · simp [e, l, g, ← mul_assoc, mul_right_comm, hr.ne']
    · simp [e, l, Ne.symm e]
  have hi : Integrable (fun z => g z.2 * T i.succ j z.1 z.2) (slab P) :=
    ((hd _ _).bulk P hp).bdd_mul (hg.comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun z => hb' z.2)
  have h := (hd 0 j).window hp f hf.continuous hb
  simp_rw [slice_test hd hc i j f g hf hg hb hb' der] at h
  exact (integral_prod _ hi).trans h

/-- Widening the cosine window recovers the whole slab integral
without imposing a first spatial moment on the stress. -/
theorem cosine_test_limit {G : ℝ × Space → ℝ} (hi : Integrable G (slab P)) (i : Fin 3) :
    Tendsto (fun n : ℕ => ∫ z, cos ((↑(n+1) : ℝ)⁻¹ * z.2 i) * G z ∂slab P)
      atTop (𝓝 (∫ z, G z ∂slab P)) := by
  let H (n : ℕ) (z : ℝ × Space) := cos ((↑(n+1) : ℝ)⁻¹ * z.2 i) * G z
  have ht : Tendsto (fun n => ∫ z, H n z ∂slab P) atTop (𝓝 (∫ z, G z ∂slab P)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖G z‖) ?_ hi.norm ?_ ?_
    · intro n
      exact (show Continuous (fun z : ℝ × Space =>
        cos ((↑(n+1) : ℝ)⁻¹ * z.2 i)) by fun_prop).aestronglyMeasurable.mul
        hi.aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun z => ?_
      unfold H
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)
    · refine Eventually.of_forall fun z => ?_
      have lim : Tendsto (fun n : ℕ => (↑(n+1) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      have hl := (Real.continuous_cos.tendsto _).comp (lim.mul_const (z.2 i))
      simpa [Function.comp_def, H] using hl.mul_const (G z)
  exact ht

/-- The space-time integral of each stress vanishes if the corresponding
momentum density returns after P. This extends the compact-support result
to the integrable tails allowed by Decaying. -/
theorem recurrent_stress (hd : ∀ μ ν, Decaying (T μ ν)) (hc : Conserved T)
    (hp : 0 < P) (i : Fin 3) (j : Fin 4) (ret : ∀ x, T 0 j P x = T 0 j 0 x) :
    (∫ z, T i.succ j z.1 z.2 ∂slab P) = 0 := by
  let G (z : ℝ × Space) := T i.succ j z.1 z.2
  let H (n : ℕ) (z : ℝ × Space) := cos ((↑(n+1) : ℝ)⁻¹ * z.2 i) * G z
  have hi : Integrable G (slab P) := (hd _ _).bulk P hp.le
  have ht : Tendsto (fun n => ∫ z, H n z ∂slab P) atTop (𝓝 (∫ z, G z ∂slab P)) :=
    cosine_test_limit hi i
  have zero (n : ℕ) : (∫ z, H n z ∂slab P) = 0 := by
    have w := sine_window hd hc hp.le i j (R := ↑(n+1)) (by positivity)
    simp only [ret, sub_self] at w
    exact w
  simp only [zero] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- Integral on a time slab when each spatial slice has the same integral. -/
theorem slab_constant {f : ℝ × Space → ℝ} {C : ℝ} (hp : 0 ≤ P)
    (hi : Integrable f (slab P)) (h : ∀ t, 0 ≤ t → (∫ x, f (t, x)) = C) :
    (∫ z, f z ∂slab P) = P * C := by
  unfold slab at *
  rw [integral_prod _ hi]
  have e : (∫ t in Ioc 0 P, ∫ x, f (t, x)) = ∫ _t in Ioc 0 P, C :=
    integral_congr_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact h t ht.1.le)
  rw [e, ← intervalIntegral.integral_of_le hp, intervalIntegral.integral_const]
  simp

/-- Time-integrated trace of an isolated recurrent state. The tensor
need not be symmetric. It uses upper indices and signature (+,−,−,−). -/
theorem recurrent_trace (hd : ∀ μ ν, Decaying (T μ ν)) (hc : Conserved T)
    (hp : 0 < P) (ret : ∀ (k : Fin 3) x, T 0 k.succ P x = T 0 k.succ 0 x)
    {s : ℝ × Space → ℝ} (tr : ∀ t x, T 0 0 t x -
      ∑ k : Fin 3, T k.succ k.succ t x = s (t, x)) :
    (∫ z, s z ∂slab P) = P * ∫ x, T 0 0 0 x := by
  let G (k : Fin 3) (z : ℝ × Space) := T k.succ k.succ z.1 z.2
  have hi (k) : Integrable (G k) (slab P) := (hd _ _).bulk P hp.le
  have h0 (k) : (∫ z, G k z ∂slab P) = 0 := recurrent_stress hd hc hp k _ (ret k)
  have e : s = fun z => T 0 0 z.1 z.2 - ∑ k, G k z :=
    funext fun z => (tr z.1 z.2).symm
  rw [e, integral_sub ((hd 0 0).bulk P hp.le) (integrable_finsetSum _ (fun k _ => hi k)),
    integral_finsetSum _ (fun k _ => hi k)]
  simp only [h0, Finset.sum_const_zero, sub_zero]
  exact slab_constant hp.le ((hd 0 0).bulk P hp.le) (fun _ => decaying_energy hd hc)

end Zitter.SelfField
