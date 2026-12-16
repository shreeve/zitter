/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.CausalFubini

/-!
# Energy-first Feynman integral of the regulated triangle

This is the original three-propagator integrand with real loop energy
and the same +iε in every pole. At no stage do we exchange the spatial
integral with the unrotated energy integral. The UV subtraction is made
before spatial integration.
-/

noncomputable section
namespace Zitter.Causal
open MeasureTheory Vertex Filter Topology Complex

variable {n : ℕ} {m w W ε : ℝ} {p k : Spacetime}

def realEnergy (G : Fin 4 → SpinMatrix n) (m w W ε : ℝ) (p k : Spacetime) (q : Space) :=
  ∫ x : ℝ, line G m w ε p k q x - line G m W ε p k q x

/-- The Feynman-gauge diagram with a Pauli-Villars mass and real energy.
The imaginary part here gives the real part after multiplication by -i.
The electromagnetic normalization e² and the Feynman rule are input. -/
def amplitude (G : Fin 4 → SpinMatrix n) (m e2 w W ε : ℝ) (p k : Spacetime) :=
  e2 / (2*Real.pi)^4 * (∫ q : Space, realEnergy G m w W ε p k q).im

variable (G : Fin 4 → SpinMatrix n) (hm : 0 < m) (hp : Q p = m ^ 2) (hk : Q k = m ^ 2)
  (ht : Q (k - p) < 0) (hw : 0 < w) (hW : w ≤ W)

private theorem vertical_cont (z : ℂ) (l : FourSpace) {d : ℝ} (hd : 0 < d) :
    Continuous (fun ε : ℝ => z / euclidDen d ε l ^ 3) := by
  have h : Continuous (fun ε : ℝ => euclidDen d ε l ^ 3) := by
    unfold euclidDen
    fun_prop
  exact (continuous_const (y := z)).div h (fun ε => pow_ne_zero 3 (euclid_nonzero hd ε l))

include hm ht hw hW

theorem subtraction_int (ε : ℝ) :
    Integrable (Function.uncurry (subtraction G m w W ε p k)) (area.prod volume) := by
  obtain ⟨_,hf,h⟩ := pv_bound G hm ht hw hW
  refine (hf.comp_snd area).mono' (subtraction_meas _ _ _ _ _ _ _).aestronglyMeasurable ?_
  filter_upwards [ae_square (volume : Measure FourSpace)] with a ha
  exact h a.1 ha ε a.2

private theorem wick_tendsto :
    Tendsto (fun ε : ℝ => ∫ a, Function.uncurry (subtraction G m w W ε p k) a ∂area.prod volume)
      (𝓝[>] 0) (𝓝 (∫ a, Function.uncurry (subtraction G m w W 0 p k) a ∂area.prod volume)) := by
  obtain ⟨_,hf,h⟩ := pv_bound G hm ht hw hW
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall fun _ => (subtraction_meas _ _ _ _ _ _ _).aestronglyMeasurable)
    ?_ (hf.comp_snd area) ?_
  · apply Eventually.of_forall
    intro ε
    filter_upwards [ae_square (volume : Measure FourSpace)] with a ha
    exact h a.1 ha ε a.2
  · filter_upwards [ae_square (volume : Measure FourSpace)] with a ha
    have l := delta_pos hm ht.le hw ha
    have r := delta_pos hm ht.le (hw.trans_le hW) ha
    let z := wickNum G m p k a.1 a.2
    have b := (vertical_cont z a.2 l).sub (vertical_cont z a.2 r)
    exact (b.tendsto 0).mono_left nhdsWithin_le_nhds

include hp hk

private theorem realEnergy_eq (hε : 0 < ε) (q : Space) :
    realEnergy G m w W ε p k q =
      -I * ∫ u, shifted p k (subtraction G m w W ε p k) u q ∂area := by
  obtain ⟨a,b,e⟩ := line_formula G hp hk hε w q
  obtain ⟨c,d,g⟩ := line_formula G hp hk hε W q
  rw [realEnergy, integral_sub a c, e, g, ← integral_sub b d, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [in_square] with u hu
  obtain ⟨i,j⟩ := rotated_line G hm ht hw hε q hu
  obtain ⟨s,t⟩ := rotated_line G hm ht (hw.trans_le hW) hε q hu
  simp only [j, t, shifted, subtraction, integral_sub i s, mul_sub]

/-- Exact equality between the energy-first real-time diagram and
the absolutely integrable four-dimensional Euclidean subtraction. -/
theorem rotate_triangle (hε : 0 < ε) :
    Integrable (realEnergy G m w W ε p k) ∧
    (∫ q, realEnergy G m w W ε p k q) =
      -I * ∫ a, Function.uncurry (subtraction G m w W ε p k) a ∂area.prod volume := by
  obtain ⟨h,e⟩ := spatial_fubini p k (subtraction_meas G m w W ε p k)
    (subtraction_int G hm ht hw hW ε)
  have t := funext (realEnergy_eq G hm hp hk ht hw hW hε)
  rw [t]
  exact ⟨h.const_mul _, by rw [integral_const_mul, e]⟩

/-- Removal of the causal regulator after all integrations. -/
theorem causal_limit (e2 : ℝ) :
    Tendsto (fun ε => amplitude G m e2 w W ε p k) (𝓝[>] 0)
      (𝓝 (-e2 / (2*Real.pi)^4 *
        (∫ a, Function.uncurry (subtraction G m w W 0 p k) a ∂area.prod volume).re)) := by
  have h := (Complex.continuous_re.continuousAt.tendsto.comp (wick_tendsto G hm ht hw hW))
    |>.const_mul (-e2 / (2*Real.pi)^4)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [amplitude, (rotate_triangle G hm hp hk ht hw hW hε).2]
  simp only [Function.comp_apply, neg_mul, neg_im, I_mul_im, mul_neg, neg_div]

omit hw hW in
/-- The integral over real spatial momenta of the absolute value after
energy integration decays at least as fast as the inverse squared mass.
The constant is independent of the causal regulator ε. -/
theorem spatial_decay {b V : ℝ} (hb : 0 < b) (hV : 0 ≤ V) :
    ∃ B ≥ (0 : ℝ), ∀ w : ℝ, b ≤ w → ∀ ε : ℝ, 0 < ε →
      (∫ q, ‖realEnergy G m w (w+V) ε p k q‖) ≤ B / w := by
  obtain ⟨B,hB,d⟩ := pv_mass_bound G hm ht hb hV
  refine ⟨B,hB,?_⟩
  intro w hw ε hε
  have h := hb.trans_le hw
  have j := le_add_of_nonneg_right (a := w) hV
  have r := subtraction_int G hm ht h j ε
  have e := realEnergy_eq G hm hp hk ht h j hε
  simp only [e, norm_mul, norm_neg, norm_I, one_mul]
  refine (spatial_norm p k (subtraction_meas G m w (w+V) ε p k) r).trans ?_
  rw [integral_prod _ r.norm]
  have c : Integrable (fun _ : Param => B/w) area := integrable_const _
  have a : (∫ _ : Param, B/w ∂area) = B/w := by
    rw [square_integral c]
    simp
  refine le_trans ?_ a.le
  apply integral_mono_ae r.norm.integral_prod_left c
  filter_upwards [in_square] with u hu
  exact d w hw ε u hu

end Zitter.Causal
