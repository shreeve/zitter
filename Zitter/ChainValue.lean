/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainGain

/-!
# A tight error radius with one measurement of finite precision

Both sources of measurement error are charged in full. A single
pair of opposite signals saturates the bound. Strict improvement
is obtained without differentiating the optimal radius.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop
open Polynomial

namespace Recovery

variable {p q : ℝ[X]} {K H G W : ℝ → ℝ} {n : ℕ} {t c : ℝ}

theorem tilted_samples (l : ∀ r : ℝ[X], r.natDegree ≤ n →
    readout r.eval (Cut.dual q W) = t * readout r.eval (Cut.dual p W))
    (k : ℕ) (hk : k ≤ n) :
    sample k (Cut.dual q W) = t * sample k (Cut.dual p W) := by
  have a := l (X^k) (by simpa using hk)
  simpa only [sample,readout,eval_pow,eval_X,mul_comm] using a

theorem tilted_zeros
    (z : ∀ k < n, (∫ v in Icc (0 : ℝ) 1, Cut.dual p W v * v ^ k) = 0)
    (l : ∀ r : ℝ[X], r.natDegree ≤ n →
      readout r.eval (Cut.dual q W) = t * readout r.eval (Cut.dual p W)) :
    ∀ k < n, (∫ v in Icc (0 : ℝ) 1, Cut.dual q W v * v ^ k) = 0 := by
  intro k hk
  have a := tilted_samples l k hk.le
  rw [sample,sample,z k hk,mul_zero] at a
  exact a

private theorem top_eq (i : IntegrableOn W (Icc 0 1))
    (d : p.degree = n)
    (z : ∀ k < n, (∫ v in Icc (0 : ℝ) 1, Cut.dual p W v * v ^ k) = 0)
    (l : ∀ r : ℝ[X], r.natDegree ≤ n →
      readout r.eval (Cut.dual q W) = t * readout r.eval (Cut.dual p W))
    (hc : 0 ≤ c) :
    c * readout p.eval (Cut.dual q W) = |c * p.leadingCoeff| * (t * threshold p W n) := by
  rw [l _ (natDegree_le_of_degree_le d.le),dual_area,abs_mul,abs_of_nonneg hc,
    ← threshold_eq i d z]
  ring

/-- An optimal algorithm when the error bar is the fraction t of
the critical value. The two error terms add with no slack. -/
theorem calibrated (i : IntegrableOn W (Icc 0 1)) (s : ∀ v ≥ 1 / 4, W v = 0)
    (d : p.degree = n)
    (z : ∀ k < n, (∫ v in Icc (0 : ℝ) 1, Cut.dual p W v * v ^ k) = 0)
    (ht : 0 ≤ t)
    (l : ∀ r : ℝ[X], r.natDegree ≤ n →
      readout r.eval (Cut.dual q W) = t * readout r.eval (Cut.dual p W))
    (hc : 0 ≤ c)
    (j : ∀ g : ℝ → ℝ, IntegrableOn g (Icc 0 1) →
      IntegrableOn (fun v => G v * g v) (Icc 0 1))
    (sgn : ∀ v ≥ 0, 0 ≤ G v ↔ 0 ≤ q.eval v)
    (exactOn : ∀ g : ℝ → ℝ, IntegrableOn g (Icc 0 1) →
      (∀ k < n, (∫ v in Icc (0 : ℝ) 1, g v * v ^ k) = 0) →
      IntegrableOn (fun v => K v * g v) (Icc 0 1) ∧
        readout G g + c * readout p.eval g = readout K g) :
    let τ := t * threshold p W n
    let b := c * p.leadingCoeff
    let R := radius G W + |b| * τ
    WithMoment K W n τ (fun y a => readout G y + b*a) R ∧
      readout K (Cut.dual q W) = R ∧ IsLeast {u | ∃ B, WithMoment K W n τ B u} R := by
  let τ := t * threshold p W n
  let b := c * p.leadingCoeff
  let R := radius G W + |b| * τ
  have zq := tilted_zeros z l
  have eq : |sample n (Cut.dual q W)| = τ := by
    rw [tilted_samples l n le_rfl,abs_mul,abs_of_nonneg ht]
    rfl
  have a : WithMoment K W n τ (fun y x => readout G y + b*x) R := by
    refine data_upper i ((abs_nonneg _).trans_eq eq) j (fun g m _ w => ?_)
    obtain ⟨u,v⟩ := exactOn g m w
    have e : readout p.eval g = p.leadingCoeff * sample n g := Cut.test_leading m w d
    rw [e,← mul_assoc] at v
    exact ⟨u,v⟩
  have y := (exactOn _ (Cut.dual_int q i) zq).2
  rw [aligned_value sgn W,top_eq i d z l hc] at y
  refine ⟨a,y.symm,⟨_,a⟩,?_⟩
  rintro u ⟨B,o⟩
  have w := data_lower o (Cut.dual_int q i) (dual_support s q) zq (Cut.abs_dual q W) eq.le
  exact y.trans_le ((le_abs_self _).trans w)

/-- The smaller moment forces a strict improvement whenever the
tolerance is below threshold. Equality in the old estimate would
force the full moment back again. -/
theorem strict_reduction (i : IntegrableOn W (Icc 0 1))
    (nz : ¬ W =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0)
    (d : p.degree = n)
    (ht : t < 1)
    (l : ∀ r : ℝ[X], r.natDegree ≤ n →
      readout r.eval (Cut.dual q W) = t * readout r.eval (Cut.dual p W))
    (j : ∀ g : ℝ → ℝ, IntegrableOn g (Icc 0 1) →
      IntegrableOn (fun v => H v * g v) (Icc 0 1))
    (sign : ∀ v ≥ 0, ∀ y, 0 ≤ H v * y ↔ 0 ≤ p.eval v * y) :
    readout H (Cut.dual q W) < radius H W := by
  let F := Cut.dual q W
  have m := j _ (Cut.dual_int q i)
  have w := (j _ i).abs
  have b : ∀ v, |H v * F v| = |H v * W v| := by
    intro v
    rw [abs_mul,abs_mul,Cut.abs_dual]
  have a : ∀ᵐ v ∂volume.restrict (Icc (0 : ℝ) 1), H v * F v ≤ |H v * W v| :=
    Eventually.of_forall fun v => (le_abs_self _).trans_eq (b v)
  refine lt_of_le_of_ne (integral_mono_ae m w a) ?_
  intro e
  have k : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
      fun v => |H v * W v| - H v * F v := a.mono (fun _ hv => sub_nonneg.mpr hv)
  have r := (integral_eq_zero_iff_of_nonneg_ae k (w.sub m)).mp (by
    rw [integral_sub w m]
    exact sub_eq_zero.mpr e.symm)
  have y : readout p.eval F = radius p.eval W := by
    apply integral_congr_ae
    filter_upwards [r,Cut.interior_ae] with v hv hv'
    have c : 0 ≤ H v * F v :=
      abs_eq_self.mp ((b v).trans (sub_eq_zero.mp hv))
    have u := (sign v hv'.1.le _).mp c
    change p.eval v * F v = |p.eval v * W v|
    rw [← abs_of_nonneg u,abs_mul,abs_mul,Cut.abs_dual]
  have pos := area_pos i nz (p := p) (by intro hp; simp [hp] at d)
  have z := l p (natDegree_le_of_degree_le d.le)
  rw [dual_area] at z
  exact (mul_lt_of_lt_one_left pos ht).ne (z.symm.trans y)

end Recovery

end Zitter.BubbleChain
