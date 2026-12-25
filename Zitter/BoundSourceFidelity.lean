/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundSourceLimit

/-!
# Uniform fidelity and spatial control at fixed energy
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {m z : ℝ} {V : ℝ → ℝ} {a : Orbital} {ι : Type*} {l : Filter ι}
  [l.IsCountablyGenerated] {ψ χ : ι → Orbital} {U W : ι → ℝ → ℝ} {β : ι → ℝ}

theorem Fits.source_products (f : Fits m z V a) (t : Tendsto β l (𝓝 0))
    (k : ∀ᶠ i in l, Fits m z (U i) (ψ i) ∧ (ψ i).E = a.E ∧
      0 ≤ β i ∧ ∀ s, 0 < s → |U i s - V s| ≤ β i / s)
    (j : ∀ᶠ i in l, Fits m z (W i) (χ i) ∧ (χ i).E = a.E ∧
      0 ≤ β i ∧ ∀ s, 0 < s → |W i s - V s| ≤ β i / s) :
    Tendsto (fun i => ∫ r in Ioi (0 : ℝ), mixed (ψ i) (χ i) r) l
      (𝓝 (weight a.P a.Q)) := by
  let R := max 1 ((2 + z) / (m - a.E))
  have u : 1 ≤ R := le_max_left _ _
  have h : 2 + z ≤ R * (m - a.E) :=
    (div_le_iff₀ (sub_pos.mpr f.bound)).mp (le_max_right _ _)
  let C := 2 * exp (2 * m * z) + 4 * R ^ 2
  have b := integrableOn_add_rpow_Ioi_of_lt (by norm_num : (-2 : ℝ) < -1)
    (by norm_num : -(1 : ℝ) < 0)
  refine tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := fun i => mixed (ψ i) (χ i))
    (f := density a.P a.Q) _ ?_ ?_ (b.integrable.const_mul (2 * C ^ 2)) ?_
  · filter_upwards [k, j] with i hi ji using
      (paired_integrable hi.1.radial hi.1.localized ji.1.radial ji.1.localized).aestronglyMeasurable
  · filter_upwards [k, j] with i hi ji
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have p := mem_Ioi.mp hr
    have x : (ψ i).P r ≤ C / (r + 1) := hi.1.uniform_amplitude p le_rfl u (by rwa [hi.2.1])
    have y : (χ i).P r ≤ C / (r + 1) := ji.1.uniform_amplitude p le_rfl u (by rwa [ji.2.1])
    have c : mixed (ψ i) (χ i) r ≤ 2 * (ψ i).P r * (χ i).P r := by
      unfold mixed
      linarith only [mul_le_mul (hi.1.components r p).2.le (ji.1.components r p).2.le
        (ji.1.components r p).1 (hi.1.pos r p).le]
    have d := mul_le_mul x y (ji.1.pos r p).le ((hi.1.pos r p).le.trans x)
    change ‖mixed (ψ i) (χ i) r‖ ≤ 2 * C ^ 2 * (r + 1) ^ (-2 : ℝ)
    rw [Real.norm_eq_abs, abs_of_pos (hi.1.pair_pos ji.1 p), rpow_neg (by positivity), rpow_two]
    linarith only [c, d, show C / (r + 1) * (C / (r + 1)) =
      C ^ 2 * ((r + 1) ^ 2)⁻¹ by rw [← inv_pow]; ring]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have p := f.source_amplitudes t k (mem_Ioi.mp hr)
    have q := f.source_amplitudes t j (mem_Ioi.mp hr)
    rw [density, sq, sq]
    exact (p.1.mul q.1).add (p.2.mul q.2)

/-- Uniformly for every measurable position test. There is no restriction
on the shape or scale of the region. -/
theorem Fits.source_fidelity (f : Fits m z V a) (t : Tendsto β l (𝓝 0))
    (k : ∀ᶠ i in l, Fits m z (U i) (ψ i) ∧ (ψ i).E = a.E ∧
      0 ≤ β i ∧ ∀ s, 0 < s → |U i s - V s| ≤ β i / s) :
    let p := spinor a.P a.Q spinUp
    let q := fun i => spinor (ψ i).P (ψ i).Q spinUp
    Tendsto (fun i => waveFidelity p (q i)) l (𝓝 1) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, ∀ s : Set Position, MeasurableSet s →
        |chance p s - chance (q i) s| < δ := by
  intro p q
  have b : ∀ᶠ i in l, Fits m z V a ∧ a.E = a.E ∧
      0 ≤ β i ∧ ∀ s, 0 < s → |V s - V s| ≤ β i / s := by
    filter_upwards [k] with i hi
    exact ⟨f, rfl, hi.2.2.1, fun s hs => by
      rw [sub_self, abs_zero]; exact div_nonneg hi.2.2.1 hs.le⟩
  have n : Tendsto (fun i => weight (ψ i).P (ψ i).Q) l (𝓝 (weight a.P a.Q)) := by
    simpa only [weight, density, mixed, sq] using f.source_products t k k
  have u := f.source_products (ψ := fun _ => a) (U := fun _ => V) t b k
  have r := f.radial.weight_pos f.regular f.localized
  have c : Tendsto (fun i => waveFidelity p (q i)) l (𝓝 1) := by
    have d := (u.pow 2).div (n.const_mul (weight a.P a.Q)) (mul_pos r r).ne'
    rw [sq, div_self (mul_pos r r).ne'] at d
    simp only [p, q, waveFidelity_eq, fidelity]
    exact d
  refine ⟨c, fun δ hδ => ?_⟩
  filter_upwards [k, c.eventually (lt_mem_nhds (show 1 - δ ^ 2 < 1 by
    linarith [sq_pos_of_pos hδ]))] with i hi ci
  intro s hs
  have d := chance_estimate f.radial f.regular f.localized hi.1.radial hi.1.regular
    hi.1.localized s hs
  change (chance p s - chance (q i) s) ^ 2 ≤ 1 - waveFidelity p (q i) at d
  exact lt_of_pow_lt_pow_left₀ 2 hδ.le (by rw [sq_abs]; linarith only [d, ci])

end Zitter.BoundElectron
