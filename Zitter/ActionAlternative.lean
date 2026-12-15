/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.LogGrowth
import Zitter.MomentumVirial

/-!
# The price of bounded virial change at the energy threshold

No uniform kinetic bound. If the signed momentum moment change
stays bounded along any sequence going to infinity, then either
|E| < m or the action weights are summable on every geometric grid.
Summability forces growing mean squared action, even between grid
points and even if the moment is only tested at sparse times.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

open Real
variable {E L r : ℝ} {f : ℝ × Space → ℝ}

/-- The bound on the virial change may hold on an arbitrarily
sparse set. Only local integrability is required of the action.
At equality the restriction on the weights holds for every grid. -/
theorem bounded_virial_alternative (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j))
    (hv : ∀ P : ℝ, 0 < P → Integrable (actionDensity q a ψ) (slab P))
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) (hm : 0 < m) (hq : q ≠ 0) {Y : ℝ}
    (late : ∀ t : ℝ, ∃ P : ℝ, t ≤ P ∧
      (∀ i : Fin 3, Integrable (fun x : Space => x i *
        (totalStress q a ψ 0 i.succ P x - totalStress q a ψ 0 i.succ 0 x))) ∧
      |virialChange (totalStress q a ψ) P| ≤ Y) :
    |E| < m ∨ (|E| = m ∧ ∀ r : ℝ, 0 < r →
      Summable (fun n : ℕ => actionWeight m (actionDensity q a ψ) (4^n * r))) := by
  have obs (s : ℝ) (hs : 0 < s) : ∃ P : ℝ, s ≤ P ∧ traceGap m E ψ P ≤ Y := by
    obtain ⟨P, hp, hi, b⟩ := late s
    rw [coupled_virial eq src ha hψ hd (hs.trans_le hp) hi energy] at b
    exact ⟨P, hp, b⟩
  rcases lt_trichotomy |E| m with lo | sat | hi
  · exact Or.inl lo
  · refine Or.inr ⟨sat, fun s hs => ?_⟩
    obtain ⟨A, C, _, _, h⟩ := weighted_growth eq src ha hψ charge hd hv energy hm sat
    have pos : 0 < q^2 / (32*π*√2) := by positivity
    apply summable_of_sum_range_le (c := (m * ((A + C * travel ψ s)^2 / s) +
      (1 + 6*C^2) * Y) / (q^2 / (32*π*√2)))
    · intro n
      exact (actionWeight_range hm (fun _ => density_nonneg _) (by positivity)).1.le
    intro n
    obtain ⟨P, hp, b⟩ := obs (4^n*s) (by positivity)
    rw [le_div_iff₀ pos, mul_comm]
    exact (h s hs n P hp).trans (add_le_add_right (mul_le_mul_of_nonneg_left b (by positivity)) _)
  have pd := sub_pos.mpr hi
  obtain ⟨P, hp, b⟩ := obs ((|Y|+1)/(|E|-m)) (by positivity)
  have p := lt_of_lt_of_le (by positivity) hp
  have g := excess_gap (m := m) (E := E) hψ.continuous charge hm p
  linarith only [(div_le_iff₀ pd).mp hp, g, b, le_abs_self Y]


/-- Small weights along just one grid force the prefix average
to go to infinity along all real times. No continuity is required. -/
theorem action_mean_diverges (hm : 0 < m) (hf : ∀ z, 0 ≤ f z)
    (hv : ∀ P : ℝ, 0 < P → Integrable f (slab P))
    (small : Tendsto (fun n : ℕ => actionWeight m f (4^n)) atTop (𝓝 0)) :
    Tendsto (fun P => (∫ z, f z ∂slab P) / P) atTop atTop := by
  apply tendsto_atTop.2
  intro y
  let K := |y| + 1
  have hk : 0 < K := by unfold K; positivity
  have hy : y ≤ K := (le_abs_self _).trans (le_add_of_nonneg_right one_pos.le)
  have h4 : (1:ℝ) < 4 := by norm_num
  have c : 0 < m / √(m^2+4*(4*K)/3) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (small.eventually (gt_mem_nhds c))
  filter_upwards [eventually_ge_atTop ((4:ℝ)^N*4)] with P hp
  have p : 0 < P := lt_of_lt_of_le (by positivity) hp
  have w := (le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mpr hp
  obtain ⟨n, lo, hi⟩ := exists_nat_pow_near ((one_le_pow₀ h4.le).trans w) h4
  have hn : N ≤ n := Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ h4).mp (w.trans_lt hi))
  have t : 4*4^n ≤ P := by linarith only [(le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mp lo]
  have u : P ≤ 4*(4*4^n) := by
    rw [pow_succ'] at hi
    linarith only [hi]
  apply hy.trans
  rw [le_div_iff₀ p]
  by_contra! bad
  have le := integral_mono_measure (slab_le t) (Eventually.of_forall hf) (hv P p)
  have a : (∫ z, f z ∂slab (4*4^n)) ≤ 4*K*(4*4^n) := by
    linarith only [le, bad, mul_le_mul_of_nonneg_left u hk.le]
  exact (hN n hn).not_ge (actionWeight_lower hm hf (by positivity) (hv _ (by positivity)) a)

/-- The kinetic and virial observations need not be simultaneous.
A bounded mean action at arbitrarily late times rules out equality. -/
theorem sparse_virial_strict (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j))
    (hv : ∀ P : ℝ, 0 < P → Integrable (actionDensity q a ψ) (slab P))
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) (hm : 0 < m) (hq : q ≠ 0) {Y : ℝ}
    (late : ∀ t : ℝ, ∃ P : ℝ, t ≤ P ∧
      (∀ i : Fin 3, Integrable (fun x : Space => x i *
        (totalStress q a ψ 0 i.succ P x - totalStress q a ψ 0 i.succ 0 x))) ∧
      |virialChange (totalStress q a ψ) P| ≤ Y)
    (quiet : ∀ t : ℝ, ∃ P : ℝ, t ≤ P ∧
      (∫ z, actionDensity q a ψ z ∂slab P) ≤ L * P) :
    |E| < m := by
  rcases bounded_virial_alternative eq src ha hψ charge hd hv energy hm hq late with lo | ⟨_, s⟩
  · exact lo
  have h := (s 1 one_pos).tendsto_atTop_zero
  simp only [mul_one] at h
  have d := action_mean_diverges hm (fun _ => density_nonneg _) hv h
  obtain ⟨t, ht⟩ := eventually_atTop.1
    ((d.eventually (eventually_gt_atTop L)).and (eventually_gt_atTop (0 : ℝ)))
  obtain ⟨P, hp, bound⟩ := quiet t
  obtain ⟨gt, p⟩ := ht P hp
  exfalso
  exact gt.not_ge ((div_le_iff₀ p).mpr bound)


private theorem grid_lower (hm : 0 < m) (hf : ∀ z, 0 ≤ f z)
    (hv : ∀ P : ℝ, 0 < P → Integrable f (slab P)) (hr : 0 < r)
    (hl : 0 < L) (n : ℕ)
    (bound : (∫ z, f z ∂slab (4^(n+1)*r)) ≤ L * ((n:ℝ)+1)^2 * (4^(n+1)*r)) :
    (1 / ((n+1:ℕ) : ℝ)) * (m / √(m^2 + 4*L/3)) ≤ actionWeight m f (4^n * r) := by
  rw [pow_succ', mul_assoc 4] at bound
  apply le_trans _ (actionWeight_lower hm hf (by positivity) (hv _ (by positivity)) bound)
  rw [Nat.cast_add, Nat.cast_one, one_div, inv_mul_eq_div, ← div_mul_eq_div_div]
  apply div_le_div_of_nonneg_left hm.le (by positivity)
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have b : (1:ℝ) ≤ ((n:ℝ)+1)^2 := one_le_pow₀ (le_add_of_nonneg_left (by positivity))
  linarith only [mul_le_mul_of_nonneg_left b (sq_nonneg m)]

/-- Summability is incompatible even with quadratic growth of the
mean action in the interval number. The times are geometric, so the
allowed growth here is quadratic in the logarithm of elapsed time. -/
theorem log_square_nonsummable (hm : 0 < m) (hf : ∀ z, 0 ≤ f z)
    (hv : ∀ P : ℝ, 0 < P → Integrable f (slab P)) (hr : 0 < r)
    (hl : 0 < L)
    (bound : ∀ n : ℕ, (∫ z, f z ∂slab (4^(n+1)*r)) ≤ L * ((n:ℝ)+1)^2 * (4^(n+1)*r)) :
    ¬ Summable (fun n : ℕ => actionWeight m f (4^n * r)) := by
  intro h
  have pos : 0 < m / √(m^2 + 4*L/3) := by positivity
  have b := Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun n => grid_lower hm hf hv hr hl n (bound n)) h
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 1).mp
  apply (b.mul_right (m / √(m^2 + 4*L/3))⁻¹).congr
  intro n
  rw [mul_assoc, mul_inv_cancel₀ pos.ne', mul_one]

/-- A slowly rising action ceiling is sufficient. Check it only
at the endpoints of one grid, unrelated to the virial test times. -/
theorem log_square_virial_strict (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j))
    (hv : ∀ P : ℝ, 0 < P → Integrable (actionDensity q a ψ) (slab P))
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) (hm : 0 < m) (hq : q ≠ 0) {Y : ℝ}
    (late : ∀ t : ℝ, ∃ P : ℝ, t ≤ P ∧
      (∀ i : Fin 3, Integrable (fun x : Space => x i *
        (totalStress q a ψ 0 i.succ P x - totalStress q a ψ 0 i.succ 0 x))) ∧
      |virialChange (totalStress q a ψ) P| ≤ Y)
    (hr : 0 < r) (hl : 0 < L)
    (bound : ∀ n : ℕ, (∫ z, actionDensity q a ψ z ∂slab (4^(n+1)*r)) ≤
      L * ((n:ℝ)+1)^2 * (4^(n+1)*r)) : |E| < m := by
  rcases bounded_virial_alternative eq src ha hψ charge hd hv energy hm hq late with lo | ⟨_, s⟩
  · exact lo
  exact (log_square_nonsummable hm (fun _ => density_nonneg _) hv hr hl bound (s r hr)).elim


/-- Even an unbounded virial change is allowed if it can be
arbitrarily small compared with log(P/r) at arbitrarily late times.
Only those times need finite weighted momentum differences. -/
theorem sublog_virial_strict (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (charge : ∀ t, chargeAt ψ t = 1)
    (hd : ∀ i j, Decaying (totalStress q a ψ i j))
    (hl : 0 < L)
    (action : ∀ P : ℝ, 0 < P → Integrable (actionDensity q a ψ) (slab P) ∧
      (∫ z, actionDensity q a ψ z ∂slab P) ≤ L * P)
    (energy : (∫ x, totalStress q a ψ 0 0 0 x) = E) (hm : 0 < m) (hq : q ≠ 0)
    (hr : 0 < r) (late : ∀ c : ℝ, 0 < c → ∀ t : ℝ, ∃ P : ℝ, t ≤ P ∧
      (∀ i : Fin 3, Integrable (fun x : Space => x i *
        (totalStress q a ψ 0 i.succ P x - totalStress q a ψ 0 i.succ 0 x))) ∧
      |virialChange (totalStress q a ψ) P| ≤ c * log (P/r)) :
    |E| < m := by
  by_contra! h
  have gap (c : ℝ) (hc : 0 < c) (t : ℝ) (ht : 0 < t) :
      ∃ P : ℝ, t ≤ P ∧ traceGap m E ψ P ≤ c * log (P/r) := by
    obtain ⟨P, hp, hi, b⟩ := late c hc t
    rw [coupled_virial eq src ha hψ hd (ht.trans_le hp) hi energy] at b
    exact ⟨P, hp, b⟩
  rcases h.eq_or_lt with sat | gt
  · obtain ⟨c, hc, cost⟩ :=
      traceGap_log_lower eq src ha hψ charge hd hl action energy hm sat.symm hq
    obtain ⟨b, hb, lower⟩ := cost r hr
    let T := exp ((2*b+1)/c) * r
    obtain ⟨P, hp, g⟩ := gap (c/2) (by positivity) T (by unfold T; positivity)
    have j := (le_div_iff₀ hr).mpr hp
    have big : 1 ≤ P/r := (Real.one_le_exp (by positivity)).trans j
    have le := lower P (by simpa using (le_div_iff₀ hr).mp big)
    have ll := Real.log_le_log (Real.exp_pos _) j
    rw [Real.log_exp, div_le_iff₀ hc] at ll
    linarith only [ll, le, g]
  have pos := sub_pos.mpr gt
  obtain ⟨P, hp, g⟩ := gap (r*(|E|-m)) (by positivity) r hr
  have p := hr.trans_le hp
  have u := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos p hr))
    (mul_pos hr pos).le
  rw [show r*(|E|-m)*(P/r-1) = P*(|E|-m) - r*(|E|-m) by field_simp] at u
  linarith only [excess_gap hψ.continuous charge hm p (E := E), g, u, mul_pos hr pos]

end Zitter.SelfField
