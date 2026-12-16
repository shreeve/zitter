/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainBest
import Zitter.ChainTransfer
import Zitter.ChainWeight

/-!
# The sharp condition is attained at every positive momentum

A single weighted L1 extremal polynomial optimizes all spacelike
kernels after normalization. Combine this with the classification
to rule out even a sequence tending to condition one at excluded
powers for fixed physical parameters and momentum.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop


open Polynomial

namespace Cut

variable {g : ℝ → ℝ} {x : ℝ} {n : ℕ} {p : ℝ[X]}

/-- A nonzero polynomial cannot erase a density with nonzero integral. -/
private theorem test_pos (i : IntegrableOn g (Icc 0 1))
    (e : (∫ v in Icc (0 : ℝ) 1, g v) ≠ 0) (hp : p ≠ 0) :
    0 < variation (fun v => p.eval v * g v) := by
  have l := (i.continuousOn_mul p.continuous.continuousOn isCompact_Icc).abs
  have a : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun v => |p.eval v * g v| :=
    Eventually.of_forall fun _ => abs_nonneg _
  apply lt_of_le_of_ne (integral_nonneg_of_ae a)
  intro z
  have h := (integral_eq_zero_iff_of_nonneg_ae a l).mp z.symm
  apply e
  refine Eq.trans (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_) (by simp)
  filter_upwards [h, p.roots.toFinset.finite_toSet.countable.ae_notMem
    (volume.restrict (Icc (0 : ℝ) 1))] with v hv hn
  exact (mul_eq_zero.mp (abs_eq_zero.mp hv)).resolve_left fun b =>
    hn (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr b))

/-- One polynomial works simultaneously for every positive spacelike x
provided the Cauchy response is nonzero there. It minimizes the actual
absolute integral of the given spectrum among all universally valid
weights. Only the normalizing scalar changes with x. -/
theorem best_all (i : IntegrableOn g (Icc 0 1)) (s : ∀ v > 1 / 4, g v = 0)
    (e : ∀ x > 0, (∫ v in Icc (0 : ℝ) 1, g v / (v + 1 / x)) ≠ 0) (n : ℕ) :
    ∃ p : ℝ[X], p.Monic ∧ p.degree = n ∧ ∀ x > 0, p.eval (-1 / x) ≠ 0 ∧
      ExactWeight (fun v => p.eval v / p.eval (-1 / x)) n x ∧
      ∀ w, ExactWeight w n x →
        variation (fun v => p.eval v / p.eval (-1 / x) * (g v / (v + 1/x))) ≤
        variation (fun v => w v * (g v / (v + 1/x))) := by
  obtain ⟨q,m,d,b⟩ := least_monic i n
  refine ⟨q,m,d,fun x hx => ?_⟩
  have j := kernel_int i hx
  have deg := natDegree_le_of_degree_le d.le
  have nz : q.eval (-1 / x) ≠ 0 := by
    intro h
    have r := transfer i hx deg b (p := q) (r := 1) (by simp) (by simp)
    rw [h,abs_zero,zero_mul] at r
    exact (test_pos j (e x hx) m.ne_zero).not_ge r
  refine ⟨nz,(exact_iff hx).mpr ⟨C (q.eval (-1 / x))⁻¹ * q,
    (natDegree_C_mul_le ..).trans deg,?_,?_⟩,?_⟩
  · rw [eval_mul,eval_C,inv_mul_cancel₀ nz]
  · filter_upwards with v
    rw [eval_mul,eval_C,div_eq_inv_mul]
  intro w hw
  obtain ⟨r,hr,t,h⟩ := forced_polynomial hx hw
  have l := on_support (g := fun v => g v / (v + 1/x)) h
    (fun v hv => by simp [s v hv])
  have ll : variation (fun v => w v * (g v / (v + 1/x))) =
      variation (fun v => r.eval v * (g v / (v + 1/x))) := by
    apply integral_congr_ae
    filter_upwards [l] with v hv
    exact congrArg (fun t => |t|) hv
  have mm (v : ℝ) : |q.eval v / q.eval (-1 / x) * (g v / (v + 1/x))| =
      |q.eval v * (g v / (v + 1/x))| / |q.eval (-1 / x)| := by
    rw [div_mul_eq_mul_div,abs_div]
  rw [ll]
  unfold variation
  simp_rw [mm]
  rw [integral_div,div_le_iff₀ (abs_pos.mpr nz),mul_comm _ |q.eval (-1 / x)|]
  exact transfer i hx deg b hr t

end Cut

/-- The best attainable relative conditioning is reached for every
momentum by the same polynomial, after renormalization. -/
theorem optimum (S : Species) {α : ℝ} (hα : 0 < α) (n : ℕ) :
    ∃ p : ℝ[X], p.Monic ∧ p.degree = n ∧ ∀ x > 0, p.eval (-1 / x) ≠ 0 ∧
      IsLeast {k | ∃ w, Cut.ExactWeight w n x ∧ k = weighted S α n x w}
        (weighted S α n x (fun v => p.eval v / p.eval (-1 / x))) := by
  obtain ⟨p,m,d,h⟩ := Cut.best_all (spectral_int S α (n+1))
    (fun _ hv => spectral_support S _ _ hv.le)
    (fun x hx => by
      rw [← chain_dispersion S α (Nat.succ_pos n) hx]
      exact (pow_pos (response_pos S hα hx) _).ne') n
  refine ⟨p,m,d,fun x hx => ?_⟩
  obtain ⟨nz,b,l⟩ := h x hx
  refine ⟨nz,⟨_,b,rfl⟩,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  exact div_le_div_of_nonneg_right (l w hw) (abs_nonneg _)

namespace Mixed
open Cut

variable {u w v x α : ℝ} {n : ℕ}
variable (hu : u ∈ Icc (0.00483633159 : ℝ) 0.00483633181)
  (hw : w ∈ Icc (0.000287566 : ℝ) 0.000287604)

/-- At the excluded powers the best condition is strictly above one,
even if the multiplier is allowed to depend on the spectrum. -/
theorem strict_gap (hα : 0 < α) (hx : 0 < x) (bad : 5 < n + 1) (exc : n + 1 ≠ 11) :
    let S := leptons hu hw
    ∃ K > (1 : ℝ), ∀ f, ExactWeight f n x → K ≤ weighted S α n x f := by
  obtain ⟨p,_,_,h⟩ := optimum (leptons hu hw) hα n
  obtain ⟨_,⟨f,b,hf⟩,best⟩ := h x hx
  have l : weighted (leptons hu hw) α n x f ≠ 1 := by
    intro eq
    exact ((exact_classification hu hw hα hx n).mp ⟨f,b,eq⟩).elim bad.not_ge exc
  refine ⟨_,(one_le_weighted _ hα hx b).lt_of_ne l.symm,fun g hg => ?_⟩
  rw [← hf]
  exact best ⟨g,hg,rfl⟩

end Mixed

end Zitter.BubbleChain
