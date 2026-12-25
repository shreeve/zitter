/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundChargeError

/-!
# Reaching an arbitrary larger second moment at fixed energy and magnetic reading
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z B E G u v t : ℝ} {μ ν ω : Measure ℝ≥0}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ω]

variable {M δ ε : ℝ} {ξ : Measure ℝ≥0}

theorem small_fraction : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc (0 : ℝ) 1 := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t i j using ⟨i, (mem_Iio.mp j).le⟩

theorem far_error (h : μ.real univ = z) (i : t ∈ Icc (0 : ℝ) 1) :
    ChargeError μ (farSource μ M t) (z * t) :=
  charge_blend i h ((single_total measureReal_nonneg _).trans h)

theorem far_field (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (M r : ℝ) (hr : 0 < r) :
    Tendsto (fun t => shells (farSource μ M t) r) (𝓝[>] 0) (𝓝 (shells μ r)) := by
  apply small_source_error (β := id) (c := μ.real univ / r)
    (tendsto_id.mono_left nhdsWithin_le_nhds)
  filter_upwards [small_fraction] with t ht
  rw [id_eq, div_mul_eq_mul_div]
  exact (far_error rfl (Ioc_subset_Icc_self ht)).field hr

theorem far_energy (hm : 0 < m) (hz : 0 < z) (hu : z < 1)
    (h : μ.real univ = z) (M : ℝ) :
    Tendsto (fun t => (orbital (farSource μ M t) m).E) (𝓝[>] 0) (𝓝 (orbital μ m).E) := by
  refine field_limit (farSource μ M) μ hm (by rwa [h]) h.le hu ?_ (far_field μ M)
  filter_upwards [small_fraction] with t ht
  rw [far_total h (Ioc_subset_Icc_self ht)]
  exact ⟨hz, le_rfl⟩

theorem far_edge (hm : 0 < m) (hB : B ≠ 0) (hz : 0 < z) (hu : z < 1)
    (h : μ.real univ = z) (k : ν.real univ = z)
    (a : (orbital μ m).E < E) (b : (orbital ν m).E = E)
    (u : nuclearSecond ν < M)
    (l : ∀ t ∈ Ico (0 : ℝ) 1, (orbital (blend μ ν t) m).E < E)
    {P : ℝ → Prop} (v : ∀ᶠ y in 𝓝 (magneticG ν B m), P y) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1,
      (orbital (blend (farSource μ M t) (farSource ν M t) s) m).E = E →
      P (magneticG (blend (farSource μ M t) (farSource ν M t) s) B m) := by
  refine edge_limit hm hB hz hu h k l ?_ (far_field μ M) (far_field ν M) v
  filter_upwards [small_fraction, (far_energy hm hz hu h M).eventually (gt_mem_nhds a),
    far_increase hm (by rwa [k]) (by rwa [k]) u] with t ht i j
  have q := Ioc_subset_Icc_self ht
  exact ⟨far_total h q, far_total k q, i, b.symm.trans_lt j⟩

/-- Charge distributions arbitrarily close in total variation can have
exactly the same E and g and a specified larger second moment. Here the
two deviations along the original energy contour are given as input. -/
theorem far_triangle (hm : 0 < m) (hB : B ≠ 0) (hz : 0 < z) (hu : z < 1)
    (h : μ.real univ = z) (k : ν.real univ = z) (j : ω.real univ = z)
    (a : (orbital μ m).E < E) (b : (orbital ν m).E = E) (d : (orbital ω m).E = E)
    (x : magneticG ν B m < G) (y : G < magneticG ω B m)
    (l : ∀ t ∈ Ico (0 : ℝ) 1, (orbital (blend μ ν t) m).E < E)
    (r : ∀ t ∈ Ico (0 : ℝ) 1, (orbital (blend μ ω t) m).E < E)
    (p : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ ∧ nuclearSecond μ < M ∧ ChargeError ξ μ δ)
    (q : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) ν ∧ nuclearSecond ν < M ∧ ChargeError ξ ν δ)
    (w : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) ω ∧ nuclearSecond ω < M ∧ ChargeError ξ ω δ)
    (e : δ < ε) :
    ∃ t ∈ Ioc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) 1,
      let ρ := blend (farSource μ M t) (blend (farSource ν M t) (farSource ω M t) s) v
      ρ.real univ = z ∧ (orbital ρ m).E = E ∧ magneticG ρ B m = G ∧
      Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) ρ ∧ nuclearSecond ρ = M ∧ ChargeError ξ ρ ε := by
  have c := far_edge hm hB hz hu h k a b q.2.1 l (P := fun u => u ≤ G)
    ((gt_mem_nhds x : ∀ᶠ u in 𝓝 (magneticG ν B m), u < G).mono (fun _ h => h.le))
  have f := far_edge hm hB hz hu h j a d w.2.1 r (P := fun u => G ≤ u)
    ((lt_mem_nhds y : ∀ᶠ u in 𝓝 (magneticG ω B m), G < u).mono (fun _ h => h.le))
  have i : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < (ε - δ) / z :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos (sub_pos.mpr e) hz))
  have m' := far_increase hm (by rwa [k]) (by rwa [k]) q.2.1
  have n' := far_increase hm (by rwa [j]) (by rwa [j]) w.2.1
  have u := (far_energy hm hz hu h M).eventually (gt_mem_nhds a)
  obtain ⟨t, ht, t', t₁, t₂, t₃, t₄, t₅⟩ :=
    (small_fraction.and (i.and (u.and (m'.and (n'.and (c.and f)))))).exists
  have ht' := Ioc_subset_Icc_self ht
  obtain ⟨s, hs, v, hv, e₁, e₂⟩ := triangle_level hm hB hz hu
    (far_total h ht') (far_total k ht') (far_total j ht') t₁ (b.symm.trans_lt t₂)
      (d.symm.trans_lt t₃) t₄ t₅
  have p' := far_second (by rwa [h]) p.2.1 p.1 ht
  have q' := far_second (by rwa [k]) q.2.1 q.1 ht
  have w' := far_second (by rwa [j]) w.2.1 w.1 ht
  have i' := blend_second hs q'.1 w'.1
  have v' := blend_second hv p'.1 i'.1
  refine ⟨t, ht, s, hs, v, hv,
    blend_total hv (far_total h ht') (blend_total hs (far_total k ht') (far_total j ht')),
    e₁, e₂, v'.1, ?_, ?_⟩
  · rw [v'.2, i'.2, p'.2, q'.2, w'.2]
    ring
  have g := (p.2.2.trans (far_error (M := M) h ht')).blend
    ((q.2.2.trans (far_error (M := M) k ht')).blend
      (w.2.2.trans (far_error (M := M) j ht')) hs) hv
  exact fun F d i => (g F d i).trans (by linarith only [(lt_div_iff₀ hz).mp t'])

end Zitter.BoundElectron
