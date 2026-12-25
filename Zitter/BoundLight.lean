/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundEnclosure

/-!
# From nuclear radius information to errors for light one-electron ions
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m E b q d p L A B x y r t G D H : ℝ} {P Q : ℝ → ℝ} {K : ℕ}

theorem size_positive (μ : Measure ℝ≥0) (hm : 0 < m) (hz : 0 < q) (s : ℝ) :
    0 ≤ sizeFactor m q μ s := by
  have i : 0 ≤ electricMoment μ s := integral_nonneg (fun _ => by positivity)
  unfold sizeFactor
  positivity

/-- Two ordinary charge radii suffice. Here r bounds the rms radius and
t bounds the cube root of the third moment, both in reduced Compton units.
The numerical hypotheses allow exact rational arithmetic in applications. -/
theorem light_ion (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hz : 0 < μ.real univ) (hs : 4 * (μ.real univ) ^ 2 < 3)
    (hm : 0 < m) (ha : -m < E) (hb : b ≠ 0)
    (h : Eigen m E (shells μ) (spinor P Q spinUp))
    (reg : Regular P Q) (pos : ∀ r, 0 < r → 0 < P r)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ)
    (j : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 3) μ)
    (a : (∫ R : ℝ≥0, (R : ℝ) ^ 2 ∂μ) ≤ μ.real univ * (r / m) ^ 2)
    (c : (∫ R : ℝ≥0, (R : ℝ) ^ 3 ∂μ) ≤ μ.real univ * (t / m) ^ 3)
    (zu : μ.real univ ≤ q) (ps : p ≤ 2 * root (μ.real univ)) (dh : d ≤ 1 - root (μ.real univ))
    (nr : 0 < r) (nt : 0 < t) (hl : 0 < L) (hp : 1 + 2 * L < p) (hd : 0 < d)
    (lx : 2 * q * r ≤ x) (ly : 2 * q * t ≤ y)
    (kx : 1 ≤ (2.7 : ℝ) ^ K * x) (ky : 1 ≤ (2.7 : ℝ) ^ K * y)
    (ke : 0 < 1 - K * (2 - p)) (na : 0 < A) (nb : 0 ≤ B)
    (ea : 2 * q ^ 2 * (x ^ 2 / (1 - K * (2 - p))) /
      (p * (p + 1) * (p * (p - 1))) ≤ A)
    (eb : q ^ 2 * (y ^ 3 / (1 - K * (2 - p))) /
      ((p + 1) * (p + 2) * (p * (p - 1))) ≤ B)
    (rg : 4 * A ≤ G) (rv : 6 * A < D * d)
    (rh : (8 / 3) * (2 * B + 4 * (1 + 1 / L) * 3 * A ^ 2 / d) /
      (p - 1 - 2 * L) < H) :
    let z := μ.real univ
    let g := readout m b (shells μ) P Q
    let ref := spinor (ground m z) (small m z) spinUp
    E / m - root z ≤ A ∧ g - diracG z ≤ G ∧
    -H < reducedShift z g (E / m) ∧ reducedShift z g (E / m) ≤ 0 ∧
    ∀ s : Set Position, MeasurableSet s → |chance (spinor P Q spinUp) s - chance ref s| < D := by
  obtain ⟨hu, w⟩ := subcritical hz hs
  have v := root_lt_one hz hu
  have high := hz.trans_le zu
  have l (R X : ℝ) (n : 0 < R) (e : 2 * q * R ≤ X) :
      2 * (m * μ.real univ) * (R / m) ≤ X ∧ 0 < X := by
    rw [show 2 * (m * μ.real univ) * (R / m) = 2 * μ.real univ * R by field_simp]
    exact ⟨le_trans (by gcongr) e, lt_of_lt_of_le (by positivity) e⟩
  let f := 2 * root (μ.real univ)
  have fl : 0 < f := by unfold f; linarith
  have fu : f ≤ 2 := by unfold f; linarith
  have u := size_from_radius μ hm hz fl (by norm_num; exact fu : f ≤ ((2 : ℕ) : ℝ))
    (by positivity) (l _ _ nr lx).1 i a
  have v' := size_from_radius μ hm hz (show 0 < f + 1 by positivity)
    (by norm_num; linarith : f + 1 ≤ ((3 : ℕ) : ℝ)) (by positivity) (l _ _ nt ly).1 j c
  have ax := power_ceiling (n := 2) (p := f) (l _ _ nr lx).2 kx
    (by norm_num; linarith) (by norm_num; exact fu) ke
  have ay := power_ceiling (n := 3) (p := f + 1) (l _ _ nt ly).2 ky
    (by norm_num; linarith) (by norm_num; linarith) ke
  have e := cap_enclosure hz hu zu (by linarith : 1 < p) ps
    (size_positive μ hm hz _) (size_positive μ hm hz _) (u.2.trans ax) (v'.2.trans ay) ea eb
  have bound := reduced_g_interval μ hz hs hm ha hb h reg pos hl (by linarith)
    u.1 v'.1 e.1 e.2
  have hi := (residual_enclosure hz hu hl hp ps hd dh nb A).trans_lt rh
  have g : readout m b (shells μ) P Q - diracG (μ.real univ) ≤ 4 * A := by
    linarith only [bound.2.1, mul_le_mul_of_nonneg_right v.le na.le]
  dsimp only
  refine ⟨bound.1, g.trans rg, (neg_lt_neg hi).trans_le bound.2.2.1, bound.2.2.2, ?_⟩
  intro s ms
  have n : 0 < D := pos_of_mul_pos_left ((show 0 < 6 * A by positivity).trans rv) hd.le
  have y : 0 < 2 - diracG (μ.real univ) := by rw [diracG]; linarith
  apply ((one_probe_probability μ hz hu hm ha hb h reg pos).2.2.2.2 s ms).trans_lt
  rw [← mul_div_assoc, div_lt_iff₀ y]
  unfold diracG at g ⊢
  linarith only [g, rv, mul_le_mul_of_nonneg_left dh n.le]

end Zitter.BoundElectron
