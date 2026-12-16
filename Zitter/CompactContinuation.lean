/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith

/-!
# Continuation of a bounded ordinary differential equation

A C¹ autonomous system has a global solution if, up to each finite
time, the endpoints of its local solutions lie in one compact set.
Picard existence on that compact set gives a uniform step in both
directions. We use this to continue the planar Maxwell--Dirac system.
-/
noncomputable section
namespace Zitter.SelfField
open Set Filter Topology Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {V : E → E} {u v : ℝ → E} {s t a b c : ℝ}

private abbrev solvesNear (V : E → E) (u : ℝ → E) (s : ℝ) : Prop :=
  ∀ᶠ y in 𝓝 s, HasDerivAt u (V (u y)) y

private theorem agree_near (hV : ContDiff ℝ 1 V) (hu : solvesNear V u s)
    (hv : solvesNear V v s) (e : u s = v s) : u =ᶠ[𝓝 s] v := by
  obtain ⟨K,U,hU,hL⟩ := (hV.contDiffAt (x := u s)).exists_lipschitzOnWith
  have l := hu.self_of_nhds.continuousAt.eventually (eventually_mem_set.mpr hU)
  rw [e] at hU
  have r := hv.self_of_nhds.continuousAt.eventually (eventually_mem_set.mpr hU)
  exact ODE_solution_unique_of_eventually (v := fun _ y => V y)
    (s := fun _ => U) (K := K) (Eventually.of_forall fun _ => hL)
    (hu.and l) (hv.and r) e

private theorem agree_along (hV : ContDiff ℝ 1 V)
    (hu : ∀ x ∈ Icc a b, solvesNear V u x) (hv : ∀ x ∈ Icc a b, solvesNear V v x)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (e : u s = v s) : u t = v t := by
  have step (z) (hz : z ∈ Icc a b) : ∀ᶠ w in 𝓝[Icc a b] z, u z = v z ↔ u w = v w := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    by_cases p : u z = v z
    · filter_upwards [agree_near hV (hu z hz) (hv z hz) p] with y hy
      exact iff_of_true p hy
    · have d := ((hu z hz).self_of_nhds.continuousAt.sub (hv z hz).self_of_nhds.continuousAt)
      filter_upwards [d.eventually_ne (sub_ne_zero.mpr p)] with w hw
      exact iff_of_false p (sub_ne_zero.mp hw)
  exact (isPreconnected_Icc.induction₂ (fun x y => u x = v x ↔ u y = v y) step
    (fun _ _ _ _ _ _ h g => h.trans g) (fun _ _ _ _ h => h.symm) hs ht).mp e

private theorem join_ode (hV : ContDiff ℝ 1 V) (hab : a ≤ b) (hbc : b ≤ c)
    (hu : ∀ y ∈ Icc a b, solvesNear V u y) (hv : ∀ y ∈ Icc b c, solvesNear V v y)
    (e : u b = v b) :
    ∃ w, EqOn w u (Icc a b) ∧ EqOn w v (Icc b c) ∧ ∀ y ∈ Icc a c, solvesNear V w y := by
  let w := fun y => if y ≤ b then u y else v y
  have l {z : ℝ} (h : z ≤ b) : w z = u z := ite_eq_left h
  have r {z : ℝ} (h : b ≤ z) : w z = v z := by
    rcases h.eq_or_lt with rfl | p
    · exact (l le_rfl).trans e
    exact ite_eq_right (not_le.mpr p)
  have inherit (z : ℝ → E) (y : ℝ) (p : solvesNear V z y) (q : w =ᶠ[𝓝 y] z) :
      solvesNear V w y := by
    filter_upwards [p, eventually_eventually_nhds.mpr q] with s hs he
    have f : w =ᶠ[𝓝 s] z := he
    rw [f.self_of_nhds]
    exact f.hasDerivAt_iff.mpr hs
  refine ⟨w, fun _ hz => l hz.2, fun _ hz => r hz.1, fun y hy => ?_⟩
  rcases lt_trichotomy y b with p | rfl | p
  · exact inherit u y (hu y ⟨hy.1, p.le⟩) ((gt_mem_nhds p).mono fun _ h => l h.le)
  · have g := agree_near hV (hu y ⟨hab, le_rfl⟩) (hv y ⟨le_rfl,hbc⟩) e
    apply inherit u y (hu y ⟨hab, le_rfl⟩)
    filter_upwards [g] with t ht
    exact (le_total t y).elim (fun h => l h) (fun h => (r h).trans ht.symm)
  · exact inherit v y (hv y ⟨p.le, hy.2⟩) ((lt_mem_nhds p).mono fun _ h => r h.le)

variable [CompleteSpace E]

private theorem uniform_step (hV : ContDiff ℝ 1 V) {K : Set E} (hK : IsCompact K) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ K, ∀ s : ℝ, ∃ u : ℝ → E, u s = x ∧
      ∀ y ∈ Icc (s - d) (s + d), solvesNear V u y := by
  refine hK.induction_on (p := fun S => ∃ d : ℝ, 0 < d ∧ ∀ x ∈ S, ∀ s : ℝ,
    ∃ u : ℝ → E, u s = x ∧ ∀ y ∈ Icc (s - d) (s + d), solvesNear V u y) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, fun _ h => h.elim⟩
  · rintro s t h ⟨d,hd,g⟩
    exact ⟨d,hd,fun x hx => g x (h hx)⟩
  · rintro S T ⟨d,hd,g⟩ ⟨e,he,f⟩
    refine ⟨min d e, lt_min hd he, fun x hx s => ?_⟩
    rcases hx with h | h
    · obtain ⟨u,hu,hu'⟩ := g x h s
      exact ⟨u, hu, fun y hy => hu' y (Icc_subset_Icc
        (sub_le_sub_left (min_le_left d e) _) (add_le_add_right (min_le_left d e) _) hy)⟩
    obtain ⟨u,hu,hu'⟩ := f x h s
    exact ⟨u, hu, fun y hy => hu' y (Icc_subset_Icc
      (sub_le_sub_left (min_le_right d e) _) (add_le_add_right (min_le_right d e) _) hy)⟩
  · intro x _
    obtain ⟨r,hr,ε,hε,H⟩ :=
      (hV.contDiffAt (x := x)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt 0
    refine ⟨closedBall x r, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hr),
      ε/2, half_pos hε, fun y hy s => ?_⟩
    obtain ⟨u, hu, w⟩ := H y hy
    refine ⟨fun z => u (z - s), by simpa, fun z hz => ?_⟩
    rcases hz with ⟨hz₁,hz₂⟩
    filter_upwards [Ioo_mem_nhds (show s - ε < z by linarith)
      (show z < s + ε by linarith)] with t ht
    have k := w (t - s) (by rw [mem_Ioo] at ht ⊢; constructor <;> linarith)
    simpa only [Function.comp_def, one_smul] using!
      k.scomp t ((hasDerivAt_id' t).sub_const s)

private theorem solve_compact (hV : ContDiff ℝ 1 V) (x : E) (T : ℝ) (hT : 0 ≤ T)
    {K : Set E} (hK : IsCompact K)
    (bound : ∀ u : ℝ → E, ∀ t ∈ Icc 0 T, u 0 = x →
      (∀ y ∈ Icc (-t) t, HasDerivAt u (V (u y)) y) → u (-t) ∈ K ∧ u t ∈ K) :
    ∃ u : ℝ → E, u 0 = x ∧ ∀ y ∈ Icc (-T) T, solvesNear V u y := by
  obtain ⟨d,hd,h⟩ := uniform_step hV hK
  have steps (n : ℕ) : ∀ t : ℝ, 0 ≤ t → t ≤ T → t ≤ n*d →
      ∃ u : ℝ → E, u 0 = x ∧ ∀ y ∈ Icc (-t) t, solvesNear V u y := by
    induction n with
    | zero =>
      intro t h₀ _ ht
      rw [Nat.cast_zero, zero_mul] at ht
      obtain rfl := le_antisymm ht h₀
      obtain ⟨u,hu,ε,hε,r⟩ :=
        (hV.contDiffAt (x := x)).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
      refine ⟨u, hu, ?_⟩
      rw [neg_zero, Icc_self, forall_mem_singleton]
      exact (eventually_mem_set.mpr (Ioo_mem_nhds (by linarith : 0 - ε < 0)
        (by linarith : (0 : ℝ) < 0 + ε))).mono r
    | succ n ih =>
      intro t h₀ ht hnd
      let b := max 0 (t-d)
      have hb : 0 ≤ b := le_max_left _ _
      have bt : b ≤ t := max_le h₀ (by linarith)
      have tb : t ≤ b + d := by linarith [show t-d ≤ b from le_max_right _ _]
      have nb : b ≤ n*d := by
        rw [Nat.cast_succ] at hnd
        exact max_le (mul_nonneg (Nat.cast_nonneg _) hd.le) (by linarith)
      obtain ⟨u,h₁,h₂⟩ := ih b hb (bt.trans ht) nb
      obtain ⟨left,right⟩ := bound u b ⟨hb,bt.trans ht⟩ h₁ fun y hy => (h₂ y hy).self_of_nhds
      obtain ⟨v,hv,hv'⟩ := h _ left (-b)
      obtain ⟨w,hw,hw'⟩ := h _ right b
      have l : ∀ y ∈ Icc (-t) (-b), solvesNear V v y :=
        fun y hy => hv' y (Icc_subset_Icc (by linarith) (by linarith) hy)
      have r : ∀ y ∈ Icc b t, solvesNear V w y :=
        fun y hy => hw' y (Icc_subset_Icc (by linarith) tb hy)
      obtain ⟨f,_,hu,hf⟩ := join_ode hV (neg_le_neg bt) (by linarith) l h₂ hv
      obtain ⟨g,hg,_,hg'⟩ := join_ode hV (by linarith) bt hf r
        ((hu ⟨by linarith,le_rfl⟩).trans hw.symm)
      exact ⟨g, (hg ⟨neg_nonpos.mpr h₀,hb⟩).trans ((hu ⟨neg_nonpos.mpr hb,hb⟩).trans h₁), hg'⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (T/d)
  exact steps n T hT le_rfl ((div_lt_iff₀ hd).mp hn).le

/-- A compact endpoint bound for every finite interval suffices for
global existence. The compact set may depend on the time horizon. -/
theorem global_of_compact_endpoints (hV : ContDiff ℝ 1 V) (x : E)
    (bound : ∀ T : ℝ, 0 < T → ∃ K : Set E, IsCompact K ∧
      ∀ u : ℝ → E, ∀ t ∈ Icc 0 T, u 0 = x →
      (∀ y ∈ Icc (-t) t, HasDerivAt u (V (u y)) y) → u (-t) ∈ K ∧ u t ∈ K) :
    ∃ u : ℝ → E, u 0 = x ∧ ∀ t, HasDerivAt u (V (u t)) t := by
  let R (s : ℝ) := |s| + 1
  have pos (s) : 0 < R s := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  have hit (s) : s ∈ Ioo (-R s) (R s) :=
    abs_lt.mp (lt_add_one _)
  have e (s : ℝ) : ∃ u : ℝ → E, u 0 = x ∧
      ∀ y ∈ Icc (-R s) (R s), solvesNear V u y := by
    obtain ⟨K,hK,h⟩ := bound _ (pos s)
    exact solve_compact hV x (R s) (pos s).le hK h
  choose u hu h using e
  let w := fun s => u s s
  refine ⟨w,hu 0,fun t => ?_⟩
  have local_eq : w =ᶠ[𝓝 t] u t := by
    filter_upwards [isOpen_Ioo.mem_nhds (hit t)] with y hy
    let b := min (R y) (R t)
    have p := (lt_min (pos y) (pos t)).le
    have q : |y| ≤ b := le_min (lt_add_one |y|).le (abs_lt.mpr hy).le
    have incl (s) (l : b ≤ R s) : ∀ z ∈ Icc (-b) b, solvesNear V (u s) z :=
      fun z hz => h s z (Icc_subset_Icc (neg_le_neg l) l hz)
    exact agree_along (u := u y) hV (incl y (min_le_left _ _)) (incl t (min_le_right _ _))
      ⟨neg_nonpos.mpr p,p⟩ (abs_le.mp q) ((hu y).trans (hu t).symm)
  rw [local_eq.self_of_nhds]
  exact local_eq.hasDerivAt_iff.mpr (h t t (Ioo_subset_Icc_self (hit t))).self_of_nhds

end Zitter.SelfField
