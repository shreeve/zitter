/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ScreenDifference
import Zitter.ScreenError
import Zitter.RunningGap

/-!
# Agreement of all long screened branches

Align two trajectories at their endpoints. The shifted arguments
T - N + t and S - N + t are at least t. The positive part of the
difference of the weighted ratios satisfies the finite stability
estimate. No common initial profile or coupling function is needed.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {t T N : ℝ} {z w h f : ℝ → ℝ}

private theorem shift_closed (hn : N ≤ T) (ht : t ∈ Icc 3 N) :
    T - N + t ∈ Icc 0 T := by constructor <;> linarith [ht.1, ht.2]

private theorem shift_open (hn : N ≤ T) (ht : t ∈ Ioo 3 N) :
    T - N + t ∈ Ioo 0 T := by constructor <;> linarith [ht.1, ht.2]

private theorem shift_range (p : ScreenPath T z w h f)
    (ht : t ∈ Ioo 3 N) (hn : N ≤ T) (hs : 86 ≤ N) :
    let y := T - N + t
    4 ≤ w y ∧ N - t + 4 ≤ w y ∧ w T + (N - t) - 6 / exp t ≤ w y ∧
      w y ≤ w T + (N - t) ∧ 1 - 6 / exp t ≤ h y ∧ 1 - 6 / exp t ≤ f y := by
  intro y
  have hy := shift_open hn ht
  have hi := p.late (hs.trans hn) ⟨by linarith [ht.1], hy.2.le⟩
  have hh := p.tail _ hy
  have he : 6 / exp (T - N + t) ≤ 6 / exp t :=
    div_le_div_of_nonneg_left (by norm_num) (exp_pos _) (exp_le_exp.mpr (by linarith))
  obtain ⟨h1, h2⟩ := p.drift (Ioo_subset_Icc_self hy)
  unfold y
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hh.1, hh.2, ht.2]

private theorem shift_start (p : ScreenPath T z w h f)
    (hn : N ≤ T) (hs : 86 ≤ N) (h0 : w 0 * z 0 ≤ 3) :
    w (T - N + 3) * z (T - N + 3) ≤ 3 := by
  have he : T - N + 3 ∈ Icc 3 T := by constructor <;> linarith
  exact p.flux_small h0 ⟨by linarith, he.2⟩ (by linarith [p.late (hs.trans hn) he])

private theorem shift_cont (p : ScreenPath T z w h f) (hn : N ≤ T) :
    ContinuousOn (fun t => w (T - N + t) * z (T - N + t)) (Icc 3 N) :=
  (p.inverse.mul p.continuous).comp
    (show ContinuousOn (fun x => T - N + x) (Icc 3 N) by fun_prop)
    (fun _ ht => shift_closed hn ht)

private theorem shift_deriv (p : ScreenPath T z w h f) (hn : N ≤ T) (ht : t ∈ Ioo 3 N) :
    let y := T - N + t
    HasDerivAt (fun x => w (T - N + x) * z (T - N + x))
      (fluxRate (w y) (h y) (f y) (w y * z y)) t := by
  intro y
  exact ((p.flux_deriv (shift_open hn ht)).comp t
    ((hasDerivAt_id' t).const_add (T - N))).congr_deriv (mul_one _)

variable {S : ℝ} {v u k g : ℝ → ℝ}

private theorem compare_shift (p : ScreenPath T z w h f) (q : ScreenPath S v u k g)
    (hs : 86 ≤ N) (ht : N ≤ T) (hu : N ≤ S)
    (h1 : w 0 * z 0 ≤ 3) (h2 : u 0 * v 0 ≤ 3)
    (h3 : z T = 1) (h4 : v S = 1) (ord : u S ≤ w T) :
    w T - u S ≤ 300 * (N + 1) ^ 7 / exp N := by
  let a (t : ℝ) := T - N + t
  let b (t : ℝ) := S - N + t
  let A (t : ℝ) := w (a t) * z (a t)
  let B (t : ℝ) := u (b t) * v (b t)
  let D (t : ℝ) := exp t * (A t - B t)
  let G (t : ℝ) := exp t * ((A t - B t) + (fluxRate (w (a t)) (h (a t)) (f (a t)) (A t) -
    fluxRate (u (b t)) (k (b t)) (g (b t)) (B t)))
  have hD : D N ≤ 300 * (N + 1) ^ 7 := by
    apply screen_error (G := G) hs
    · exact continuous_exp.continuousOn.mul ((shift_cont p ht).sub (shift_cont q hu))
    · intro t hx
      refine ((hasDerivAt_exp t).fun_mul
        ((shift_deriv p ht hx).sub (shift_deriv q hu hx))).congr_deriv ?_
      simp only [G, A, B, a, b, Pi.sub_apply]
      ring
    · intro t hx hp
      obtain ⟨pa, ra, ea, _, ca, _⟩ := shift_range p hx ht hs
      obtain ⟨pb, rb, _, eb, _, cb⟩ := shift_range q hx hu hs
      have ta := shift_open ht hx
      have tb := shift_open hu hx
      have tc := Ioo_subset_Icc_self ta
      have td := Ioo_subset_Icc_self tb
      have hh := screen_difference (t := t) pa pb (p.screening _ ta).1
        (q.screening _ tb).2 (q.screening _ tb).1 (p.mass _ ta).2 (by linarith [hx.1])
        (by linarith) ca cb (p.flux_range tc) (q.flux_range td) ra rb
        (p.flux_small h1 tc) (q.flux_small h2 td) hp
      exact ⟨hh.1, fun hy => hh.2 (by linarith)⟩
    · have hx : exp 3 ≤ 27 := by
        calc
          exp 3 = (exp 1) ^ 3 := by rw [← exp_natCast_mul]; norm_num
          _ ≤ (3 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith [exp_one_lt_d9]) _
          _ = _ := by norm_num
      have ha : A 3 ≤ 3 := shift_start p ht hs h1
      have hb : 0 ≤ B 3 := (q.flux_range (shift_closed hu ⟨le_rfl, by linarith⟩)).1
      unfold D
      linarith [mul_le_mul_of_nonneg_left (show A 3 - B 3 ≤ 3 by linarith) (exp_pos 3).le]
  unfold D A B a b at hD
  rw [sub_add_cancel, sub_add_cancel, h3, h4, mul_one, mul_one, mul_comm] at hD
  exact (le_div_iff₀ (exp_pos N)).mpr hD

/-- Uniform agreement of all long positive branches at equal distance from
the upper edge. N is any common lower bound on the two log hierarchies.
The kernels, normalizations and cutoffs can all be different. -/
theorem ScreenPath.agreement (p : ScreenPath T z w h f) (q : ScreenPath S v u k g)
    (hs : 86 ≤ N) (ht : N ≤ T) (hu : N ≤ S)
    (h1 : w 0 * z 0 ≤ 3) (h2 : u 0 * v 0 ≤ 3)
    (h3 : z T = 1) (h4 : v S = 1) :
    |w T - u S| ≤ 300 * (N + 1) ^ 7 / exp N := by
  rcases le_total (u S) (w T) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact compare_shift p q hs ht hu h1 h2 h3 h4 h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact compare_shift q p hs hu ht h2 h1 h4 h3 h

/-- No hypotheses about the initial ratios are needed for the actual kernels. -/
theorem RunningGap.agreement {W H M J U K P Q : ℝ → ℝ}
    (p : RunningGap T W H M J) (q : RunningGap S U K P Q)
    (hs : 86 ≤ N) (ht : N ≤ T) (hu : N ≤ S) :
    |W (exp T) - U (exp S)| ≤ 300 * (N + 1) ^ 7 / exp N := by
  obtain ⟨_, _, p', h3, h1⟩ := p.flux_path
  obtain ⟨_, _, q', h4, h2⟩ := q.flux_path
  have e := p'.agreement q' hs ht hu h1 h2 h3 h4
  exact e

end Zitter.MassScale
