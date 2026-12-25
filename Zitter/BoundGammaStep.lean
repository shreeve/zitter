/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundTinPair

/-!
# A lower bound on gamma ratios by comparison with a shifted power
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

variable {x s : ℝ}

private theorem chord_step (hx : 1 ≤ x) (hs : 0 < s) (hu : s < 1) :
    (x + s) * (x + (s - 1) / 2) ^ s ≤ x * (x + (s - 1) / 2 + 1) ^ s := by
  let a := (s - 1) / 2
  let J := fun y => log (y + s) - log y + s * (log (y + a) - log (y + a + 1))
  have d (y : ℝ) (hy : 1 ≤ y) : HasDerivAt J (deriv J y) y ∧ 0 ≤ deriv J y := by
    have p : 0 < y := by linarith
    have q : 0 < y + a := by unfold a; linarith
    have i := (hasDerivAt_id' y).add_const a
    have k := ((hasDerivAt_id' y).add_const s).log (add_pos p hs).ne'
    have g := (k.sub (hasDerivAt_log p.ne')).add
      (((i.log q.ne').sub ((i.add_const 1).log (by positivity))).const_mul s)
    change HasDerivAt J _ y at g
    rw [g.deriv]
    refine ⟨g, ?_⟩
    field_simp
    unfold a
    nlinarith only [mul_pos hs (sub_pos.mpr (pow_lt_one₀ hs.le hu (by decide : 2 ≠ 0)))]
  have m : MonotoneOn J (Ici 1) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun y h => (d y h).1.continuousAt.continuousWithinAt)
      (fun y h => (d y (interior_subset h)).1.hasDerivWithinAt)
      (fun y h => (d y (interior_subset h)).2)
  have b : J x ≤ 0 := by
    by_contra! u
    let y := max x (s / J x + 1)
    have v : x ≤ y := le_max_left _ _
    have p : 0 < y := by linarith
    have q : 0 < y + a := by unfold a; linarith
    have i := Real.log_le_sub_one_of_pos (div_pos (add_pos p hs) p)
    rw [Real.log_div (by positivity) p.ne', add_div, div_self p.ne'] at i
    have j := mul_nonpos_of_nonneg_of_nonpos hs.le
      (sub_nonpos.mpr (log_le_log q (le_add_of_nonneg_right zero_le_one)))
    have w : s / y < J x := by
      rw [div_lt_iff₀ p, mul_comm, ← div_lt_iff₀ u]
      exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have e := m hx (hx.trans v) v
    unfold J at e w
    linarith only [i,j,w,e]
  have p : 0 < x := by linarith
  have q : 0 < x + a := by unfold a; linarith
  change (x + s) * (x + a) ^ s ≤ x * (x + a + 1) ^ s
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul p.ne' (by positivity), log_rpow q, log_rpow (by positivity)]
  unfold J at b
  linarith only [b]

private theorem gamma_shift (hx : 1 ≤ x) (hs : 0 < s) (hu : s < 1) :
    x * Gamma x * (x + (s - 1) / 2) ^ s ≤ (x + s) * Gamma (x + s) := by
  have a : 0 < x := by linarith
  have b : 0 < x + s := by positivity
  have c := Gamma_pos_of_pos b
  have e := Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma
    (s := x + s) (t := x + s + 1) (a := s) (b := 1 - s)
    b (by positivity) hs (by linarith) (by ring)
  rw [show s * (x + s) + (1 - s) * (x + s + 1) = x + 1 by ring, Gamma_add_one a.ne',
    Gamma_add_one b.ne', Real.mul_rpow b.le c.le, mul_comm ((_ + _) ^ (1 - s)),
    ← mul_assoc, ← rpow_add c, add_sub_cancel, rpow_one] at e
  refine le_trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by linarith) (show x + (s - 1) / 2 ≤ x + s by linarith) hs.le)
    (mul_pos a (Gamma_pos_of_pos a)).le) ?_
  have i := mul_le_mul_of_nonneg_right e (rpow_pos_of_pos b s).le
  rw [mul_assoc (Gamma _), ← rpow_add b, sub_add_cancel, rpow_one, mul_comm (Gamma _)] at i
  exact i

/-- The lower gamma-ratio bound of Kershaw, in shifted variables.
The proof uses the recurrence, log convexity and a descending sequence. -/
theorem shifted_gamma_floor (hx : 1 ≤ x) (hs : 0 < s) (hu : s < 1) :
    Gamma x * (x + (s - 1) / 2) ^ s ≤ Gamma (x + s) := by
  let a := (s - 1) / 2
  let F := fun y => Gamma (y + s) / (Gamma y * (y + a) ^ s)
  have step (y : ℝ) (hy : 1 ≤ y) : F (y + 1) ≤ F y := by
    have p : 0 < y := by linarith
    have q : 0 < y + a := by unfold a; linarith
    have g := Gamma_pos_of_pos p
    have k := Gamma_pos_of_pos (add_pos p hs)
    unfold F
    rw [show y + 1 + s = y + s + 1 by ring, show y + 1 + a = y + a + 1 by ring,
      Gamma_add_one (add_pos p hs).ne', Gamma_add_one p.ne',
      div_le_div_iff₀ (by positivity) (by positivity)]
    unfold a
    linarith only [mul_le_mul_of_nonneg_right (chord_step hy hs hu) (mul_pos g k).le]
  have it (n : ℕ) : F (x + n) ≤ F x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact (step _ (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans ih
  have j : 1 ≤ F x := by
    by_contra! h
    obtain ⟨n, hn⟩ := exists_nat_gt (s / (1 - F x))
    let y := x + n
    have hy : 1 ≤ y := hx.trans (le_add_of_nonneg_right (Nat.cast_nonneg n))
    have p : 0 < y := by linarith
    have q : 0 < y + a := by unfold a; linarith
    have g := Gamma_pos_of_pos p
    have b : y / (y + s) ≤ F y := by
      unfold F
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      unfold a
      linarith only [gamma_shift hy hs hu]
    have d := (div_le_iff₀ (add_pos p hs)).mp (b.trans (it n))
    have l : s / (1 - F x) < y + s := by unfold y; linarith
    linarith only [d, (div_lt_iff₀ (sub_pos.mpr h)).mp l]
  have p : 0 < x := by linarith
  have q : 0 < x + a := by unfold a; linarith
  have g := Gamma_pos_of_pos p
  exact (one_le_div (by positivity : 0 < Gamma x * (x + a) ^ s)).mp j

end Zitter.BoundElectron
