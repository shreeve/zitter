/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.VertexRadial
import Zitter.WickEnergy

/-!
# The parameter square and the causal denominators

We keep both vector masses strictly positive until the very last limit.
This gives a positive lower bound on all shifted Euclidean denominators,
including the boundary of the Feynman parameter square.
-/

noncomputable section
namespace Zitter.Causal
open Complex Set MeasureTheory Vertex

abbrev Param := ℝ × ℝ
def square : Set Param := Icc 0 1 ×ˢ Icc 0 1
def area : Measure Param := volume.restrict square

theorem compact_square : IsCompact square := isCompact_Icc.prod isCompact_Icc

instance : IsFiniteMeasure area := by
  constructor
  rw [area, Measure.restrict_apply_univ]
  exact compact_square.measure_lt_top

theorem in_square : ∀ᵐ u ∂area, u ∈ square :=
  ae_restrict_mem compact_square.measurableSet

theorem square_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Param → E} (hf : Integrable f area) :
    (∫ u, f u ∂area) = ∫ v : ℝ in 0..1, ∫ r : ℝ in 0..1, f (v,r) := by
  rw [area, square, Measure.volume_eq_prod, ← Measure.prod_restrict] at hf ⊢
  rw [integral_prod _ hf]
  simp only [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le zero_le_one]

def translation (p k : Spacetime) (u : Param) :=
  center p k (u.2*u.1) (u.2*(1-u.1))

def delta (m t w : ℝ) (u : Param) :=
  offset m t w (u.2*u.1) (u.2*(1-u.1))

@[fun_prop]
theorem translation_continuous (p k : Spacetime) : Continuous (translation p k) := by
  unfold translation Vertex.center
  fun_prop

@[fun_prop]
theorem delta_continuous (m t w : ℝ) : Continuous (delta m t w) := by
  unfold delta offset
  fun_prop

theorem delta_lower {m t w : ℝ} (ht : t ≤ 0) (hw : 0 < w)
    {u : Param} (hu : u ∈ square) : min (m^2/4) (w/2) ≤ delta m t w u := by
  have h := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ht
    hu.1.1) (sub_nonneg.mpr hu.1.2)
  have h0 := hu.2.1
  have h1 := hu.2.2
  rw [delta, offset_square]
  rcases le_total (1/2) u.2 with e|e
  · apply (min_le_left _ _).trans
    have j : 1/4 ≤ u.2^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right j (sq_nonneg m),
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u.2) h,
      mul_nonneg (sub_nonneg.mpr h1) hw.le]
  · apply (min_le_right _ _).trans
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u.2) h, sq_nonneg (u.2*m)]

/-- Positive and uniform in both Feynman parameters. -/
theorem delta_pos {m t w : ℝ} (hm : 0 < m) (ht : t ≤ 0) (hw : 0 < w)
    {u : Param} (hu : u ∈ square) : 0 < delta m t w u :=
  lt_of_lt_of_le (by positivity) (delta_lower (m := m) ht hw hu)

/-- Minkowski scalar propagator denominator with Feynman boundary condition. -/
def pole (ε s : ℝ) : ℂ := s + ε*I

/-- Pair of electron denominators and one photon denominator, before
combining the fractions. The mass parameter w is a squared mass. -/
def triple (m w ε : ℝ) (p k l : Spacetime) : ℂ :=
  pole ε (Q (p-l) - m^2) * pole ε (Q (k-l) - m^2) * pole ε (Q l - w)

def combined (m w ε : ℝ) (p k l : Spacetime) (u : Param) : ℂ :=
  pole ε (Q (l - translation p k u) - delta m (Q (k-p)) w u)

theorem combined_ne {ε : ℝ} (hε : 0 < ε) (m w : ℝ) (p k l : Spacetime) (u : Param) :
    combined m w ε p k l u ≠ 0 := by
  intro e
  have d := congrArg Complex.im e
  exact hε.ne' (by simpa [combined, pole] using d)

/-- The three actual inverse propagators, re-expressed on one fixed
square while keeping the energy real and the imaginary part positive. -/
theorem combine {m ε : ℝ} {p k : Spacetime} (hp : Q p = m ^ 2) (hk : Q k = m ^ 2)
    (hε : 0 < ε) (w : ℝ) (l : Spacetime) :
    (∫ u : Param, 2 * (u.2 : ℂ) / combined m w ε p k l u ^ 3 ∂area) =
      1 / triple m w ε p k l := by
  have h : Continuous (fun u : Param => 2 * (u.2 : ℂ) / combined m w ε p k l u ^ 3) := by
    apply Continuous.div (by fun_prop) _ (fun u => pow_ne_zero 3 (combined_ne hε _ _ _ _ _ _))
    simp only [combined, Q_apply, Pi.sub_apply, pole]
    fun_prop
  have d := three_propagators (pole ε (Q (p-l)-m^2)) (pole ε (Q (k-l)-m^2))
    (pole ε (Q l-w)) (by simp [pole, sq]) (by simp [pole, sq]) (by simpa [pole] using hε)
  rw [square_integral (h.continuousOn.integrableOn_compact compact_square)]
  refine Eq.trans ?_ d
  refine intervalIntegral.integral_congr fun v _ => intervalIntegral.integral_congr fun r _ => ?_
  dsimp only [combined, translation, delta, pole]
  rw [← vertex_shift hp hk]
  push_cast
  ring

end Zitter.Causal
