/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BreitConvergence

/-!
# A single spin direction suffices after integration

In the Breit frame the two choices of transverse spin measurement
give identical answers for the full regulated integral. Neither
reading requires a form-factor decomposition of the numerator.
-/

noncomputable section
namespace Zitter.Breit
open Vertex Causal Dressed MeasureTheory Complex Filter Topology

variable {m b ε V M α : ℝ}

/-- The QED integrand with charge and only one transverse spin difference.
P is the scalar vector line with a translation by V for the subtraction. -/
def channel (a : Axis) (P : ℂ → ℂ) (m b V ε : ℝ) (q : Space) (x : ℝ) :=
  let l := four x q
  let z := invariant ε q x
  let p := breit m (-b)
  let k := breit m b
  directional a m b (triangle γhatUp m p k l) /
    (pole ε (Q (p-l)-m^2) * pole ε (Q (k-l)-m^2)) *
    (P z - P (z - V))

/-- Real part of the energy-first diagram in one transverse channel, with
the usual factor -i and e² = 4πα. -/
def axisReading (a : Axis) (P : ℂ → ℂ) (m b V α ε : ℝ) :=
  (4*Real.pi*α) / (2*Real.pi)^4 * (∫ q, ∫ x, channel a P m b V ε q x).im

private theorem channel_split (hm : 0 < m) (hb : 0 < b) (a : Axis)
    (P : ℂ → ℂ) (V ε : ℝ) (q : Space) (x : ℝ) :
    channel a P m b V ε q x =
      inserted P V γhatUp m ε (breit m (-b)) (breit m b) q x +
        (orientation a * (2*(m:ℂ)^2 / (energy m b : ℂ)^2)) *
          difference P m b V ε q x := by
  simp only [channel, directional_split hm hb, inserted, fermions, numerator,
    read_currents hm hb, difference, four, Matrix.cons_val]
  ring

/-- The single-direction prescription is convergent in the stated order.
At finite positive causal regulator the two choices give the same answer
for every scalar spectral function with a gap and absolute inverse moment. -/
theorem axis_spectrum {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {f w : X → ℝ} {d : ℝ} (hm : 0 < m) (hb : 0 < b) (hε : 0 < ε) (hV : 0 ≤ V)
    (mf : Measurable f) (mw : Measurable w) (hd : 0 < d) (hw : ∀ᵐ i ∂μ, d ≤ w i)
    (fin : Integrable (fun i => f i / w i) μ) (a : Axis) :
    let P := resolvent μ f w
    (∀ q, Integrable (channel a P m b V ε q)) ∧
      Integrable (fun q => ∫ x, channel a P m b V ε q x) ∧
      ∀ α, axisReading a P m b V α ε = reading P m b V α ε := by
  have ht : Q (breit m b - breit m (-b)) < 0 := by
    rw [breit_transfer]
    exact mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos hb)
  have t := hw.mono fun _ e => hd.trans_le e
  have l (q : Space) := (energy_exchange mf mw t fin γhatUp
    (breit_shell m (-b)) (breit_shell m b) hε hV q).1
  have r := (spatial_exchange mf mw hd hw fin γhatUp hm
    (breit_shell m (-b)) (breit_shell m b) ht hε hV 1).1
  obtain ⟨i,j,e⟩ := difference_cancels hm hb hε hV mf mw hd hw fin
  let c := orientation a * (2*(m:ℂ)^2 / (energy m b : ℂ)^2)
  dsimp only
  constructor
  · intro q
    rw [funext (channel_split hm hb a (resolvent μ f w) V ε q)]
    exact (l q).add ((i q).const_mul c)
  have energy (q : Space) :
      (∫ x, channel a (resolvent μ f w) m b V ε q x) =
        (∫ x, inserted (resolvent μ f w) V γhatUp m ε (breit m (-b)) (breit m b) q x) +
        c * ∫ x, difference (resolvent μ f w) m b V ε q x := by
    rw [funext (channel_split hm hb a (resolvent μ f w) V ε q)]
    exact (integral_add (l q) ((i q).const_mul c)).trans (by rw [integral_const_mul])
  constructor
  · rw [funext energy]
    exact r.add (j.const_mul c)
  intro α
  rw [axisReading, reading_eq hm hb, diagram, funext energy,
    integral_add r (j.const_mul c), integral_const_mul, e, mul_zero, add_zero]

/-- One massive photon. Both magnetic channels reproduce the projected
answer at fixed regulators. -/
theorem axis_vector (hm : 0 < m) (hb : 0 < b) (hε : 0 < ε) (hV : 0 ≤ V)
    {w : ℝ} (hw : 0 < w) (a : Axis) (α : ℝ) :
    axisReading a (fun z => 1 / (z - w)) m b V α ε =
      reading (fun z => 1 / (z - w)) m b V α ε := by
  have e : resolvent (Measure.dirac w) (fun _ => 1) (fun _ => w) =
      fun z : ℂ => 1 / (z - w) := by
    funext z
    simp [Dressed.resolvent]
  rw [← e]
  exact (axis_spectrum hm hb hε hV measurable_const measurable_const hw
    (Filter.Eventually.of_forall fun _ => le_rfl) (integrable_const _) a).2.2 α

/-- Replace a general continuation by the spectral representative
only at the points used in the real-energy integral. -/
theorem axis_bubble (hm : 0 < m) (hM : 0 < M) (hb : 0 < b) (hε : 0 < ε) (hV : 0 ≤ V)
    {P : ℂ → ℂ} (g : Continues (inner γhatUp M α) P) (a : Axis) :
    axisReading a P m b V α ε = reading P m b V α ε := by
  have ph := photon_continues (standard_relativistic M) hM α
  rw [gammaOf_standard] at ph
  have e := g.unique ph
  have j (q : Space) (x : ℝ) :
      channel a P m b V ε q x = channel a (photon M α) m b V ε q x := by
    have o := invariant_mem hε q x 0
    simp only [ofReal_zero, sub_zero] at o
    simp only [channel, e o, e (invariant_mem hε q x V)]
  have h := (axis_spectrum hm hb hε hV (factor_meas α) (mass_meas M)
    (by positivity : 0 < 4*M^2) (mass_threshold M) (inverse_moment hM α) a).2.2 α
  have l : axisReading a P m b V α ε = axisReading a (photon M α) m b V α ε := by
    simp only [axisReading, j]
  rw [l]
  refine h.trans ?_
  rw [reading_eq hm hb, reading_eq hm hb, ← gammaOf_standard]
  rw [← gammaOf_standard] at g
  exact (diagram_eq (standard_relativistic M) hM g hε _ _ _ _).symm

/-- Use only the charge and a single transverse spin difference.
The successive limits have exactly Schwinger's value for either axis. -/
theorem axis_schwinger (hm : 0 < m) (hα : 0 ≤ α) (a : Axis) (v : ℝ) :
    (∃ F : ℝ → ℝ, (∀ᶠ b in 𝓝[>] (0 : ℝ), Tendsto
      (axisReading a (fun z => 1 / (z - ofReal b ^ 2)) m b (m^4/b^2) α)
      (𝓝[>] 0) (𝓝 (F b))) ∧ Tendsto F (𝓝[>] 0) (𝓝 v)) ↔ v = α/(2*Real.pi) := by
  rw [← schwinger_reading_iff hm hα]
  refine exists_congr fun F => and_congr_left fun _ => eventually_congr ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  have t : 0 < b := hb
  apply tendsto_congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simpa only [single, ofReal_pow] using
    axis_vector hm t (show 0 < ε from hε) (show 0 ≤ m^4/b^2 by positivity)
      (sq_pos_of_pos t) a α

/-- With the charge-subtracted inner loop, either single spin
difference together with the charge gives the same unique coefficient. -/
theorem axis_nested (hm : 0 < m) (hM : 0 < M) (hα : 0 ≤ α)
    {A : ℝ → ℝ} (uv : Tendsto A (𝓝[>] 0) atTop) (a : Axis) (v : ℝ) :
    (∃ (P : ℂ → ℂ) (F : ℝ → ℝ), Continues (inner γhatUp M α) P ∧
      (∀ᶠ b in 𝓝[>] (0 : ℝ), Tendsto (axisReading a P m b (A b*m^2) α)
        (𝓝[>] 0) (𝓝 (F b))) ∧ Tendsto F (𝓝[>] 0) (𝓝 v)) ↔
        v = (α/Real.pi)^2 * ElectronLoop.lepton ((m/M)^2) := by
  rw [← nested_reading_iff hm hM hα uv]
  refine exists_congr fun P => exists_congr fun F => and_congr_right fun g =>
    and_congr_left fun _ => eventually_congr ?_
  filter_upwards [self_mem_nhdsWithin, uv.eventually (eventually_ge_atTop 0)] with b hb h
  apply tendsto_congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact axis_bubble hm hM hb hε (mul_nonneg h (sq_nonneg m)) g a

end Zitter.Breit
