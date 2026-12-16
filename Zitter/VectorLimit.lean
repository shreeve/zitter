/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.VectorMoment
import Zitter.Schwinger

/-!
# The massive vector response is the static limit of the projected vertex

The squared mass ratio may vary along the approach to zero momentum transfer.
In particular a photon mass regulator can be removed along any path in this
Pauli channel. The Dirac form factor has no such claim here.
-/

noncomputable section
namespace Zitter.VectorMoment
open Set Real MeasureTheory Filter Topology

variable {s z r : ℝ}
open Zitter.Vertex

private def divisor (x v : ℝ) := 1 + max 0 x * max 0 (v*(1-v))

private lemma divisor_pos (x v : ℝ) : 0 < divisor x v :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (le_max_left _ _) (le_max_left _ _))

private def scaled (p : ℝ × ℝ) (v : ℝ) : ℝ :=
  moment (max 0 p.2 / divisor p.1 v) / divisor p.1 v

private def shape (p : ℝ × ℝ) := ∫ v : ℝ in 0..1, scaled p v

private theorem shape_cont : Continuous shape := by
  have hd : Continuous (fun z : (ℝ × ℝ) × ℝ => divisor z.1.1 z.2) := by
    unfold divisor
    fun_prop
  have hu : Continuous (fun z : (ℝ × ℝ) × ℝ => max 0 z.1.2 / divisor z.1.1 z.2) :=
    (by fun_prop : Continuous (fun z : (ℝ × ℝ) × ℝ => max 0 z.1.2)).div hd
      (fun _ => (divisor_pos _ _).ne')
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := scaled) (μ := volume)
  exact (moment_continuous.comp_continuous hu (fun _ =>
    mem_Ici.mpr (div_nonneg (le_max_left _ _) (divisor_pos _ _).le))).div hd
      (fun _ => (divisor_pos _ _).ne')

private theorem shape_static (hs : 0 ≤ s) : shape (0,s) = moment s := by
  simp [shape, scaled, divisor, max_eq_right hs]

private theorem scaled_eq {x v : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (hv : v ∈ Icc (0 : ℝ) 1) :
    scaled (x,s) v = moment (s / (1 + x*(v*(1-v)))) / (1 + x*(v*(1-v))) := by
  have a : 0 ≤ v*(1-v) := mul_nonneg hv.1 (sub_nonneg.mpr hv.2)
  simp only [scaled, divisor, max_eq_right a, max_eq_right hx, max_eq_right hs]

private theorem scaled_kernel {t m v : ℝ} (ht : t ≤ 0) (hm : 0 < m) (hs : 0 ≤ s)
    (hv : v ∈ Icc (0 : ℝ) 1) :
    (∫ r : ℝ in 0..1, vectorKernel m t (s*m^2) v r) =
      scaled (-t/m^2,s) v / 2 := by
  have hx : 0 ≤ -t/m^2 := div_nonneg (by linarith) (sq_nonneg m)
  have a : 0 < 1 + -t/m^2 * (v*(1-v)) :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hx (mul_nonneg hv.1 (sub_nonneg.mpr hv.2)))
  rw [scaled_eq hx hs hv, moment, ← integral_div, ← integral_div,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  have d := offset_pos hm.ne' ht (mul_nonneg hs (sq_nonneg m)) hv (Ioo_subset_Ioc_self hr)
  have b := add_pos_of_pos_of_nonneg (sq_pos_of_pos hr.1)
    (mul_nonneg (div_nonneg hs a.le) (sub_nonneg.mpr hr.2.le))
  dsimp only [vectorKernel]
  rw [div_div, div_div, div_eq_div_iff d.ne' (mul_pos b (mul_pos a (by norm_num))).ne']
  set D := 1 + -t/m^2 * (v*(1-v)) with hD
  have e : m^2 - t*v*(1-v) = m^2*D := by rw [hD]; field_simp; ring
  rw [e]
  field_simp

private theorem vector_shape {n : ℕ} {C : Fin 4 → SpinMatrix n}
    {m : ℝ} {p k : Spacetime} (h : Relativistic C m) (hm : 0 < m)
    (hp : Q p = m ^ 2) (hk : Q k = m ^ 2) (hn : 0 < n) (ht : Q (k - p) < 0)
    (hs : 0 ≤ s) (α : ℝ) :
    vertexIntegral (gammaOf C) m (4*π*α) (s*m^2) p k =
      α / (2*π) * shape (-Q (k - p) / m^2, s) := by
  rw [vertex_kernel h hm.ne' hp hk hn ht _ (mul_nonneg hs (sq_nonneg m))]
  have e : (∫ v : ℝ in 0..1, ∫ r : ℝ in 0..1, vectorKernel m (Q (k - p)) (s*m^2) v r) =
      shape (-Q (k - p) / m^2, s) / 2 := by
    rw [shape, ← intervalIntegral.integral_div]
    exact intervalIntegral.integral_congr (fun _ hv => scaled_kernel ht.le hm hs
      (by rwa [uIcc_of_le zero_le_one] at hv))
  rw [e]
  have nz := Real.pi_pos
  field_simp

/-- Joint limit in squared vector mass and external momentum. The external
vector coupling is written e² = 4πα. No polarization or mass fit is input. -/
theorem vector_limit {ι : Type*} {l : Filter ι} {P K : ι → Spacetime} {W : ι → ℝ}
    {n : ℕ} {C : Fin 4 → SpinMatrix n} {m : ℝ}
    (hn : 0 < n) (hm : 0 < m) (modes : OnShellModes C m)
    (legs : ∀ᶠ i in l, Q (P i) = m ^ 2 ∧ Q (K i) = m ^ 2 ∧ Q (K i - P i) < 0)
    (soft : Tendsto (fun i => Q (K i - P i)) l (𝓝 0))
    (hs : 0 ≤ s) (pos : ∀ᶠ i in l, 0 ≤ W i) (mass : Tendsto W l (𝓝 s)) (α : ℝ) :
    Tendsto (fun i => vertexIntegral (gammaOf C) m (4*π*α) (W i*m^2) (P i) (K i))
      l (𝓝 (α/(2*π) * moment s)) := by
  have arg : Tendsto (fun i => -Q (K i - P i) / m^2) l (𝓝 0) := by
    simpa using soft.neg.div_const (m^2)
  have base := (shape_cont.continuousAt.tendsto.comp (arg.prodMk_nhds mass)).const_mul (α/(2*π))
  rw [shape_static hs] at base
  refine base.congr' ?_
  filter_upwards [legs,pos] with i hi hi'
  exact (vector_shape ((onShellModes_iff hm.ne').mp modes) hm hi.1 hi.2.1 hn hi.2.2 hi' α).symm

private lemma int (hs : 0 ≤ s) :
    IntegrableOn (fun r => 2*r^2*(1-r) / (r^2 + s*(1-r))) (Ioo 0 1) := by
  simp_rw [moment_integrand hs]
  exact (density_integrable (Ico_subset_Icc_self (mix_range hs))).const_mul _

theorem moment_nonneg (hs : 0 ≤ s) : 0 ≤ moment s := by
  refine setIntegral_nonneg measurableSet_Ioo ?_
  intro r hr
  have := sub_pos.mpr hr.2
  positivity

theorem moment_scaled (hs : 0 ≤ s) {d : ℝ} (hd : 1 ≤ d) :
    moment (s/d) / d ∈ Icc (moment s / d) (moment s) := by
  have p : 0 < d := by linarith
  have q := div_nonneg hs p.le
  constructor
  · apply div_le_div_of_nonneg_right _ p.le
    refine setIntegral_mono_on (int hs) (int q) measurableSet_Ioo ?_
    intro r hr
    have a := sub_pos.mpr hr.2
    have b := hr.1
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (div_le_self hs hd) a.le)
  · rw [moment, ← integral_div]
    refine setIntegral_mono_on ((int q).div_const d) (int hs) measurableSet_Ioo ?_
    intro r hr
    have a := sub_pos.mpr hr.2
    have b := hr.1
    rw [div_div]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    rw [add_mul, mul_right_comm (s/d), div_mul_cancel₀ _ p.ne']
    exact add_le_add (le_mul_of_one_le_right (sq_nonneg _) hd) le_rfl

private theorem shape_band {x : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) :
    shape (x,s) ∈ Icc (photonShape x * moment s) (moment s) := by
  have c : Continuous (scaled (x,s)) := by
    have h : Continuous (fun v => divisor x v) := by unfold divisor; fun_prop
    have u : Continuous (fun v => max 0 s / divisor x v) :=
      continuous_const.div h (fun _ => (divisor_pos _ _).ne')
    exact (moment_continuous.comp_continuous u (fun _ =>
      mem_Ici.mpr (div_nonneg (le_max_left _ _) (divisor_pos _ _).le))).div h
      (fun _ => (divisor_pos _ _).ne')
  have t (v : ℝ) (hv : v ∈ Icc 0 1) : 1 ≤ 1+x*MassScale.vpPair v :=
    le_add_of_nonneg_right (mul_nonneg hx (MassScale.vpPair_range hv).1)
  have w : ContinuousOn (fun v : ℝ => 1/(1+x*MassScale.vpPair v) * moment s) (Icc 0 1) :=
    (continuousOn_const.div (by fun_prop :
      ContinuousOn (fun v : ℝ => 1+x*MassScale.vpPair v) (Icc 0 1))
      (fun v hv => (one_pos.trans_le (t v hv)).ne')).mul continuousOn_const
  constructor
  · rw [photonShape, ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_mono_on zero_le_one
      (w.intervalIntegrable_of_Icc zero_le_one) (c.intervalIntegrable _ _)
    intro v hv
    rw [scaled_eq hx hs hv, one_div, inv_mul_eq_div]
    exact (moment_scaled hs (t v hv)).1
  · have e : (∫ _ : ℝ in 0..1, moment s) = moment s := by simp
    apply le_trans _ e.le
    apply intervalIntegral.integral_mono_on zero_le_one
      (c.intervalIntegrable _ _) intervalIntegrable_const
    intro v hv
    rw [scaled_eq hx hs hv]
    exact (moment_scaled hs (t v hv)).2

/-- Finite spacelike transfer suppresses every positive vector contribution
by at most the massless fractional suppression. -/
theorem spacelike_band {n : ℕ} {C : Fin 4 → SpinMatrix n} {m α : ℝ} {p k : Spacetime}
    (h : Relativistic C m) (hm : 0 < m) (hp : Q p = m ^ 2) (hk : Q k = m ^ 2)
    (hn : 0 < n) (ht : Q (k - p) < 0) (hs : 0 ≤ s) (hα : 0 ≤ α) :
    vertexIntegral (gammaOf C) m (4*π*α) (s*m^2) p k ∈
      Icc (photonShape (-Q (k - p)/m^2) * (α/(2*π) * moment s)) (α/(2*π) * moment s) := by
  rw [vector_shape h hm hp hk hn ht hs, mul_left_comm]
  have e := shape_band (div_nonneg (neg_nonneg.mpr ht.le) (sq_nonneg m)) hs
  exact ⟨mul_le_mul_of_nonneg_left e.1 (by positivity),
    mul_le_mul_of_nonneg_left e.2 (by positivity)⟩

theorem spacelike_continuous {n : ℕ} {C : Fin 4 → SpinMatrix n} {m : ℝ} {p k : Spacetime}
    (h : Relativistic C m) (hm : 0 < m) (hp : Q p = m ^ 2) (hk : Q k = m ^ 2)
    (hn : 0 < n) (ht : Q (k - p) < 0) (α : ℝ) :
    ContinuousOn (fun s => vertexIntegral (gammaOf C) m (4*π*α) (s*m^2) p k) (Ici 0) := by
  have g : Continuous (fun s => α/(2*π) * shape (-Q (k - p)/m^2,s)) :=
    continuous_const.mul (shape_cont.comp (continuous_const.prodMk continuous_id))
  exact g.continuousOn.congr (fun _ hs => vector_shape h hm hp hk hn ht hs α)

end Zitter.VectorMoment
