/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundPointOrder

/-!
# A strict bracket for every nontrivial screened field
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {Z q a₀ E₀ e₀ : ℝ} {W F G Y : ℝ → ℝ}

theorem Screened.matched_charge (v : Screened Z z V) (hn : 1 ≤ n)
    (a : IsLeast (channelLevels (-n) V) E)
    (w : ¬ EqOn V (point Z) (Ioi 0)) :
    let q := circularCharge n E
    q ∈ Ioo z Z ∧ E = root (q / n) := by
  intro q
  have np := zero_lt_one.trans_le hn
  have h : -n ≤ -1 ∨ 1 ≤ -n := Or.inl (by linarith)
  obtain ⟨x,i,b,P,Q,f,l,_⟩ := v.minimum h
  have ex := b.unique a
  subst x
  obtain ⟨p,r,t⟩ := v.reference hn f l i
  obtain ⟨_,j,o,u⟩ := v.sandwich h a
  have zu := v.strength.trans_lt v.subcritical
  have y : E < channelEnergy (singleShell z 0) (-n) := by
    refine j.lt_of_ne fun eq => w ?_
    rw [v.only_center (u eq)]
    exact u eq
  rw [circular_point_energy hn v.tail zu] at y
  have ql : z < q := by
    have c := pow_lt_pow_left₀ y i.1 (by decide : (2 : ℕ) ≠ 0)
    have b := root_pos (div_pos v.pos np) ((div_lt_one np).mpr (v.subcritical.trans_le hn))
    have l : 0 < E := by
      have x := (v.sandwich h a).1
      rw [circular_point_energy hn v.pos v.subcritical] at x
      exact b.trans_le x
    have d := div_pos v.tail np
    have m := root_pos l i.2
    unfold q circularCharge
    rw [mul_comm,← div_lt_iff₀ np]
    nlinarith only [c,root_sq d ((div_lt_one np).mpr (zu.trans_le hn)),
      root_sq l i.2,d,m]
  refine ⟨⟨ql,r.lt_of_ne ?_⟩,t⟩
  intro eq
  apply w
  apply o
  rw [circular_point_energy hn v.pos v.subcritical,← eq]
  exact t.symm

theorem ForceBand.core_bound (v : ForceBand Z z V) (hk : 1 ≤ k)
    (h : Channel k 1 e V P Q) (l : Regular P Q)
    (f : Channel (-(k + 1)) 1 E V A D) (m : Regular A D)
    (p : ∀ r, 0 < r → 0 < P r) (j : ∀ r, 0 < r → 0 < A r ∧ 0 ≤ D r)
    (he : 0 ≤ e) (w : ¬ EqOn V (point Z) (Ioi 0)) :
    E - e < pointGap Z k := by
  have np : 0 < k + 1 := by linarith
  have ta := div_pos v.pos np
  have tb := (div_lt_one np).mpr (by linarith only [v.subcritical,hk] : Z < k + 1)
  obtain ⟨g,u,hg,hp,a,d,_⟩ := pointGap_roots hk v.pos v.subcritical
  have y := h.coulomb_gap_of l f p (fun _ hr => (j _ hr).1)
    (fun _ hr => ⟨div_nonneg (j _ hr).2 (j _ hr).1.le,
      v.upper np f m j ta tb (mul_div_cancel₀ _ np.ne') hr⟩)
    (fun _ hr => (v.box _ hr).2) (by linarith only [he]) hk v.pos v.subcritical hg hp a d
  unfold pointGap
  simp only [← a,← d,Real.sqrt_sq hg.le,Real.sqrt_sq hp.le]
  refine y.1.lt_of_ne (fun eq => w ?_)
  have t := (f.circular_unique (fun _ hr => (j _ hr).1) v.vanish ta tb (y.2 eq)).1
  rwa [mul_div_cancel₀ _ np.ne'] at t

end Zitter.BoundElectron
