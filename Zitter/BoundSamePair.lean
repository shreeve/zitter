/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundFarTail

/-!
# Exact non-identifiability of the nuclear second moment from the 1s pair
-/

noncomputable section

namespace Zitter.BoundElectron

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {m z B E G u v t : ℝ} {μ ν ω : Measure ℝ≥0}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ω]

variable {M ε : ℝ}

/-- Every source except a single spherical shell admits arbitrarily small
charge perturbations preserving both 1s readings *exactly* while increasing
the second moment to any prescribed finite target. The alternatives share
the original tail bound beyond some finite radius, so compact sources have
compact alternatives. The required support bound is not uniform. -/
theorem same_pair_larger (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (hm : 0 < m) (hB : B ≠ 0) (hz : 0 < μ.real univ) (hu : μ.real univ < 1)
    (i : Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) μ) (a : nuclearSecond μ < M)
    (d : ∀ S, μ ≠ singleShell (μ.real univ) S) (p : 0 < ε) :
    ∃ ν : Measure ℝ≥0, IsFiniteMeasure ν ∧ ν.real univ = μ.real univ ∧
      (orbital ν m).E = (orbital μ m).E ∧ magneticG ν B m = magneticG μ B m ∧
      Integrable (fun R : ℝ≥0 => (R : ℝ) ^ 2) ν ∧ nuclearSecond ν = M ∧
      ChargeError μ ν ε ∧ ∀ᶠ R : ℝ≥0 in atTop, ν.real (Ioi R) ≤ μ.real (Ioi R) := by
  obtain ⟨ω, β, H, f, g, e, j, b, y, q, u, c⟩ := small_piece d a p
  subst μ
  obtain ⟨l, ⟨S, s, hs⟩, w, v, hw⟩ := two_replacements hm hz hu b j u c
  let z := β.real univ
  let L := singleShell z 0
  let X := singleShell z S
  let Y := endpoints z w H
  have n : L.real univ = z := single_total b.le _
  have x : X.real univ = z := single_total b.le _
  have t : Y.real univ = z := endpoints_total v.1.le v.2 _
  have n' := replace_total (ω := ω) (μ := β) n
  have x' := replace_total (ω := ω) (μ := β) x
  have t' := replace_total (ω := ω) (μ := β) t
  have k := shell_replacement hm hB hz hu (c S) hs
  have o := split_replacement hm hB hz hu j u v hw
  have r (ν : Measure ℝ≥0) [IsFiniteMeasure ν] (h : ν.real univ = z)
      (e : (orbital (ω + ν) m).E = (orbital (ω + β) m).E) (s : ℝ) (p : s ∈ Ico (0 : ℝ) 1) :
      (orbital (blend (ω + L) (ω + ν) s) m).E < (orbital (ω + β) m).E := by
    refine (strict_edge hm (by rwa [n']) (by rwa [n'])
      ((replace_total (ω := ω) (μ := β) h).trans n'.symm)
      (inner_atom_order h b ω) (l.trans_eq e.symm) p).trans_eq e
  have h (R : ℝ≥0) (h : R ≤ H) : nuclearSecond (singleShell z R) ≤ z * (H : ℝ) ^ 2 := by
    rw [nuclearSecond, single_eval b.le]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ R.coe_nonneg (by exact h) _) b.le
  have a' := replace_small n i q (single_int _ _ _) (h 0 bot_le)
  have b' := replace_small x i q (single_int _ _ _) (h S s)
  have c' := replace_small t i q (endpoints_int _ _ _ _) (by
    rw [nuclearSecond, endpoints_square v.1.le v.2]
    exact mul_le_mul_of_nonneg_right v.2 (sq_nonneg _))
  obtain ⟨δ, hδ, α, hα, σ, hσ, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
    far_triangle hm hB hz hu n' t' x' l hw hs o k (r Y t hw) (r X x hs) a' c' b' y
  have q' := Ioc_subset_Icc_self hδ
  have iL : ∀ᵐ R ∂L, R ≤ H := by simp [L, ae_iff, singleShell]
  have iX : ∀ᵐ R ∂X, R ≤ H := by simp [X, ae_iff, singleShell, s]
  have iY : ∀ᵐ R ∂Y, R ≤ H := supported_endpoints z w le_rfl
  exact ⟨_, inferInstance, h₁, h₂, h₃, h₄, h₅, h₆, no_new_tail ω q'
    (common_tail hσ (far_tail q' iL ω M)
      (common_tail hα (far_tail q' iY ω M) (far_tail q' iX ω M)))⟩

end Zitter.BoundElectron
