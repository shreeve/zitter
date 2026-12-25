/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTune

/-!
# Tuning the two shells to an energy and magnetic reading simultaneously
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m B z E R g : ℝ}

theorem far_radius (m z E R g : ℝ) (hm : 0 < m) (hz : 0 < z)
    (l : 2 / 3 * (1 + 2 * (E / m)) < g) :
    ∃ H : ℝ, R ≤ H ∧ 0 < H ∧ (E + z / H) / m < inferred g := by
  have a : 0 < inferred g * m - E := by
    have t : E / m < inferred g := by unfold inferred; linarith only [l]
    exact sub_pos.mpr ((div_lt_iff₀ hm).mp t)
  let H := max R (z / (inferred g * m - E) + 1)
  have i : z / (inferred g * m - E) < H :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have p := (div_pos hz a).trans i
  refine ⟨H, le_max_left _ _, p, (div_lt_iff₀ hm).mpr ?_⟩
  have t := (div_lt_iff₀ p).mpr
    (show z < (inferred g * m - E) * H by rw [mul_comm]; exact (div_lt_iff₀ a).mp i)
  linarith only [t]

/-- For every g between the open lower bound and the closed upper bound,
two shells at zero and a finite positive radius suffice. -/
theorem tune_reading (hm : 0 < m) (hB : B ≠ 0) (hz : 0 < z) (hu : z < 1)
    (l : m * root z < E) (p : 0 < R) (e : shellEnergy m z R = E)
    (a : 2 / 3 * (1 + 2 * (E / m)) < g) (b : g ≤ shellG m z B R) :
    ∃ H : ℝ≥0, R ≤ (H : ℝ) ∧ ∃ w ∈ Ioc 0 z,
      (orbital (endpoints z w H) m).E = E ∧ magneticG (endpoints z w H) B m = g := by
  obtain ⟨w, c, j, h⟩ := tune_path hm hz hu l p e
  let μ := fun x : ℝ => endpoints z (w x) x.toNNReal
  have d (x : ℝ) (hx : x ∈ Ici R) : (μ x).real univ = z :=
    endpoints_total (h x hx).1.1.le (h x hx).1.2 _
  have s : ContinuousOn (fun x => magneticG (μ x) B m) (Ici R) :=
    magnetic_path μ hm hB (fun x hx => by rw [d x hx]; exact ⟨hz, hu⟩) (fun n hn =>
      endpoint_continuous (R := id) (w := w) hn hz hu (fun _ hx => p.trans_le hx)
        (fun _ hx => ⟨(h _ hx).1.1.le, (h _ hx).1.2⟩) continuousOn_id c)
  have r : g ≤ magneticG (μ R) B m := by
    have v : μ R = singleShell z R.toNNReal := by simp [μ, endpoints, singleShell, j]
    rw [v]
    exact b
  obtain ⟨T, u, q, i⟩ := far_radius m z E R g hm hz a
  have y : magneticG (μ T) B m < g := by
    have v := h T u
    have k := remote_magnetic hm hB hz hu v.1.1 v.1.2
      (H := T.toNNReal) (by rwa [Real.coe_toNNReal _ q.le])
    rw [v.2, Real.coe_toNNReal _ q.le] at k
    change magneticG (endpoints z (w T) T.toNNReal) B m < g
    unfold inferred at k i
    linarith only [k, i]
  obtain ⟨S, x, t⟩ := intermediate_value_Icc' u (s.mono Icc_subset_Ici_self)
    (show g ∈ Icc (magneticG (μ T) B m) (magneticG (μ R) B m) from ⟨y.le, r⟩)
  exact ⟨S.toNNReal, by rw [Real.coe_toNNReal _ (p.trans_le x.1).le]; exact x.1,
    w S, (h _ x.1).1, (h _ x.1).2, t⟩

theorem energy_g_lower (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hm : 0 < m) (hB : B ≠ 0) (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (l : m * root (μ.real univ) < (orbital μ m).E) :
    2 / 3 * (1 + 2 * ((orbital μ m).E / m)) < magneticG μ B m := by
  have f := orbital_spec μ hm hz hu
  have b := energy_magnetism_size f.cartesian f.regular f.localized f.source f.pos
    f.energy f.bound hB
  refine b.1.lt_of_ne (fun e => ?_)
  have t := (shell_rigidity μ).mp ⟨_, b.2.2.1.mp e⟩
  exact l.ne (f.radial.energy_of_point f.regular f.pos f.energy f.bound f.source hz hu
    (shells_supported_zero μ t)).symm

end Zitter.BoundElectron
