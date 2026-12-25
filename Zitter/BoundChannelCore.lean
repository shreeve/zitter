/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundExteriorShift

/-!
# Uniform control of all charge profiles supported inside a shrinking ball
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {R : ℝ}

theorem Channel.surface (h : Channel k 1 E V P Q) (l : Regular P Q)
    (v : Source V) (he : 0 < E)
    (p : ∀ r, 0 < r → 0 < P r ∧ Q r ≤ P r ∧ (k < 0 → 0 ≤ Q r))
    (hz : 0 < z) (hr : 0 < R) (w : V R = point z R) :
    -(4 + 4 * (1 + 2 * |k|) / z) ≤ Q R / P R := by
  rcases h.index with i|i
  · exact (neg_nonpos.mpr (by positivity)).trans
      (div_nonneg ((p R hr).2.2 (by linarith)) (p R hr).1.le)
  have q := h.ratio_barrier l i one_pos he.le v (fun r a => (p r a).1) hr
  have u : z ≤ angularScale 1 E V R := by
    rw [angularScale_eq, w, point, sub_mul, div_mul_cancel₀ _ hr.ne']
    linarith only [mul_pos (add_pos one_pos he) hr]
  rw [abs_of_pos (zero_lt_one.trans_le i)]
  exact le_trans (neg_le_neg (add_le_add_right
    (div_le_div_of_nonneg_left (by have := zero_lt_one.trans_le i; positivity) hz u) _)) q

/-- The bound is uniform over charge shapes inside R, including a central
atom. The reference P is fixed by the point charge and may have an
arbitrarily small positive indicial exponent. -/
theorem channel_core_control (hk : k ≤ -1 ∨ 1 ≤ k) (hz : 0 < z) (hu : z < 1) :
    ∃ f : ℝ → ℝ, Tendsto f (𝓝[>] 0) (𝓝 0) ∧
      ∀ R : ℝ, 0 < R → R ≤ 1 → ∀ μ : Measure ℝ≥0, ∀ [IsFiniteMeasure μ],
      μ.real univ = z → (∀ r, R ≤ r → shells μ r = point z r) →
      channelEnergy μ k - channelEnergy (singleShell z 0) k ∈ Icc 0 (f R) := by
  let ω := singleShell z 0
  have j : 0 < ω.real univ := by unfold ω; rwa [single_total hz.le]
  have i : ω.real univ < 1 := by unfold ω; rwa [single_total hz.le]
  obtain ⟨_, y, A, D, g, m, q, _⟩ := channel_minimum ω hk j i
  have u : ContinuousOn (fun x => A x ^ 2) (Icc 1 2) :=
    fun r hr => ((g.upper r (one_pos.trans_le hr.1)).pow 2).continuousAt.continuousWithinAt
  obtain ⟨x,hx,mc⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr one_le_two) u
  have b := sq_pos_of_pos (q x (one_pos.trans_le hx.1)).1
  let C := 4 + 4 * (1 + 2 * |k|) / z
  refine ⟨fun r => (1 + C) * A r ^ 2 / A x ^ 2, ?_, ?_⟩
  · simpa using! ((m.leftP.pow 2).const_mul (1 + C)).div_const (A x ^ 2)
  intro R hr ht μ inst hμ w
  have a : 0 < μ.real univ := by rwa [hμ]
  have d : μ.real univ < 1 := by rwa [hμ]
  obtain ⟨_, s, P, Q, h, l, p, _⟩ := channel_minimum μ hk a d
  have z₀ : EqOn (shells ω) (point z) (Ioi 0) := shells_atom z hz
  have o := (channel_order hk j i a d (fun r hr => by
    rw [z₀ hr, ← hμ]
    exact (shells_above_point μ r hr).1)).1
  have f := h.exterior_shift l g m (spherical_source μ).1 (spherical_source ω).1 p y.1 o
    hr ht (fun r hr' => (w r hr').trans (z₀ (hr.trans_le hr')).symm)
    (c := A x ^ 2) (fun _ ur => mc ur)
  have e := h.surface l (spherical_source μ).1 s.1 p hz hr (w R le_rfl)
  refine ⟨sub_nonneg.mpr o, (le_div_iff₀ b).mpr (f.trans ?_)⟩
  unfold C
  linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg (A R)),
    mul_le_mul_of_nonneg_left (q R hr).2.1 (q R hr).1.le]

end Zitter.BoundElectron
