/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundScreenBracket

/-!
# The spin-orbit interval of a point with electrostatic screening
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {k n z E e r a b c t u v w g x y s : ℝ} {V P Q A D : ℝ → ℝ}
variable {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

variable {Z q a₀ E₀ e₀ : ℝ} {W F G Y : ℝ → ℝ}

theorem Screened.spin_orbit (v : Screened Z z V) (hk : 1 ≤ k)
    (w : ¬ EqOn V (point Z) (Ioi 0)) (a : IsLeast (channelLevels k V) e)
    (b : IsLeast (channelLevels (-(k + 1)) V) E) :
    let q := circularCharge (k + 1) E
    q ∈ Ioo z Z ∧ E = root (q / (k + 1)) ∧
      channelEnergy (singleShell Z 0) k < e ∧ e < channelEnergy (singleShell q 0) k ∧
      0 < pointGap z k ∧ pointGap z k < pointGap q k ∧
      pointGap q k < E - e ∧ E - e < pointGap Z k := by
  intro q
  obtain ⟨x,ex,ax,P,Q,h,l,p⟩ := v.minimum (Or.inr hk)
  obtain ⟨y,_,by₀,A,D,f,m,j⟩ := v.minimum (k := -(k+1)) (Or.inl (by linarith))
  have ux := ax.unique a
  have uy := by₀.unique b
  subst x y
  have hn : 1 ≤ k + 1 := by linarith
  have np := zero_lt_one.trans_le hn
  obtain ⟨i,t⟩ := v.matched_charge hn b w
  have qp : 0 < q := v.tail.trans i.1
  have qu : q < 1 := i.2.trans v.subcritical
  obtain ⟨g,u,hg,hp,h₁,h₂,_⟩ := pointGap_roots hk qp qu
  have d (r : ℝ) (hr : 0 < r) :=
    And.intro (j r hr).1 (And.intro (j r hr).2.1 ((j r hr).2.2 (neg_lt_zero.mpr np)))
  have r := v.pair h l f m (fun _ hr => (p _ hr).1) d ex.1 hk qp i.2.le t hg hp h₁ h₂
  have c : e < (g + 1) / u := by
    refine r.1.lt_of_ne (fun eq => w ?_)
    have o := (f.circular_unique (fun _ hr => (j _ hr).1) v.vanish (div_pos qp np)
      ((div_lt_one np).mpr (qu.trans_le hn)) (r.2 eq)).1
    rw [mul_div_cancel₀ _ np.ne'] at o
    rw [v.only_center o]
    exact o
  have lo := v.sandwich (Or.inr hk) a
  refine ⟨i,t,lo.1.lt_of_ne (fun eq => w (lo.2.2.1 eq)),?_,
    (spinOrbit_point hk v.tail (v.strength.trans_lt v.subcritical)).2,
    pointGap_increasing hk v.tail i.1 qu,?_,v.core_bound hk h l f m
      (fun _ hr => (p _ hr).1) (fun _ hr => ⟨(j _ hr).1,(d _ hr).2.2⟩) ex.1 w⟩
  · rwa [nodal_point_energy hk qp qu hg hp h₁ h₂]
  unfold pointGap
  simp only [← h₁,← h₂,Real.sqrt_sq hg.le,Real.sqrt_sq hp.le]
  have t₁ : E = root (q / (k + 1)) := t
  linarith only [t₁,c]

/-- Both the true core Z and the unscreened charge z at infinity can be
specified. The lower bound from just one measured energy is stricter. -/
theorem shield_interval (hk : 1 ≤ k) (h : μ {0} = 0)
    (p : 0 < μ.real univ) (a : μ.real univ < Z) (u : Z < 1) :
    let V := shield Z μ
    let z := Z - μ.real univ
    ∃ e E : ℝ, IsLeast (channelLevels k V) e ∧
      IsLeast (channelLevels (-(k + 1)) V) E ∧
      let q := circularCharge (k + 1) E
      q ∈ Ioo z Z ∧ pointGap z k < pointGap q k ∧
      E - e ∈ Ioo (pointGap q k) (pointGap Z k) := by
  intro V z
  have v := shielded h a u
  obtain ⟨e,_,i,_⟩ := v.minimum (Or.inr hk)
  obtain ⟨E,_,j,_⟩ := v.minimum (k := -(k+1)) (Or.inl (by linarith))
  have w : ¬ EqOn V (point Z) (Ioi 0) :=
    fun y => (shield_strict Z p one_pos).ne' (y (mem_Ioi.mpr one_pos))
  obtain ⟨t,_,_,_,_,b,c,d⟩ := v.spin_orbit hk w i j
  exact ⟨e,E,i,j,t,b,c,d⟩

end Zitter.BoundElectron
