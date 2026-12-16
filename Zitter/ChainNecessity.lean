/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainEnds

/-!
# A root is necessary at every phase level

Suppose p(v) times the scaled spectral jump is nonnegative. For
each level c, take the polynomial with that factor deleted. The two
summands in the intermediate value argument have compatible signs,
so they must vanish together. This works even if the phase is constant
on an interval and requires no root-counting heuristic.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Cut


open Polynomial Chebyshev

variable {Y : ℝ → ℝ} {p : ℝ[X]} {a c l r : ℝ} {n : ℕ}

theorem interior_level (hc : c ∈ levels n) : c ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hc
  have u : (k:ℝ) < n := by exact_mod_cast Finset.mem_range.mp hk
  have z : 0 < (k+1)*π/(n+1) := by positivity
  have b : (k+1)*π/(n+1) < π := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [pi_pos]
  exact ⟨by simpa using cos_lt_cos_of_nonneg_of_le_pi z.le le_rfl b,
    by simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl b.le z⟩

/-- One passage from above a level to below requires a distinct root
of the multiplier, with the indicated phase. -/
theorem passage (cy : ContinuousOn Y (Ioo 0 a)) (hc : c ∈ levels n)
    (sign : ∀ v ∈ Ioo (0 : ℝ) a, 0 ≤ p.eval v * (U ℝ n).eval (Y v))
    (hl : 0 < l) (hr : r < a) (le : l < r) (lc : c < Y l) (rc : Y r < c) :
    ∃ v ∈ Icc l r, p.eval v = 0 ∧ Y v = c := by
  let q (x : ℝ) := ∏ b ∈ (levels n).erase c, (x-b)
  let A (v : ℝ) := p.eval v * q (Y v)
  let F (v : ℝ) := Y v - c + A v
  have sub : Icc l r ⊆ Ioo 0 a := fun _ h => ⟨hl.trans_le h.1,h.2.trans_lt hr⟩
  have cont : ContinuousOn F (Icc l r) := by
    have qc : Continuous q := continuous_finsetProd _ fun _ _ => continuous_id'.sub continuous_const
    exact ((cy.mono sub).sub continuousOn_const).add
      (p.continuous.continuousOn.mul (qc.comp_continuousOn (cy.mono sub)))
  have ok (v : ℝ) (hv : v ∈ Icc l r) : 0 ≤ (Y v - c) * A v := by
    have w := sign v (sub hv)
    rw [level_product,← Finset.mul_prod_erase _ _ hc] at w
    apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < (2:ℝ)^n)
    unfold A q
    convert w using 1
    ring
  have fl : 0 ≤ F l := add_nonneg (sub_nonneg.mpr lc.le)
    (nonneg_of_mul_nonneg_right (ok l (left_mem_Icc.mpr le.le)) (sub_pos.mpr lc))
  have fr : F r ≤ 0 := add_nonpos (sub_nonpos.mpr rc.le)
    (nonpos_of_mul_nonneg_right (ok r (right_mem_Icc.mpr le.le)) (sub_neg.mpr rc))
  obtain ⟨v,hv,h⟩ := intermediate_value_Icc' le.le cont (show (0:ℝ) ∈ Icc _ _ from ⟨fr,fl⟩)
  change Y v - c + A v = 0 at h
  have zero : Y v = c := by
    have e := ok v hv
    rw [eq_neg_of_add_eq_zero_right h] at e
    nlinarith
  have q0 : q c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b hb =>
    sub_ne_zero.mpr (Finset.mem_erase.mp hb).1.symm
  have e : A v = 0 := by linarith
  rw [show A v = p.eval v * q (Y v) from rfl,zero] at e
  exact ⟨v,hv,(mul_eq_zero.mp e).resolve_right q0,zero⟩

/-- Each level is represented among the at most n real roots of p,
hence no two distinct roots can carry the same phase. -/
theorem root_injective (ha : 0 < a) (cy : ContinuousOn Y (Ioo 0 a))
    (e0 : Tendsto Y (𝓝[>] 0) (𝓝 1)) (ea : Tendsto Y (𝓝[<] a) (𝓝 (-1)))
    (nz : p ≠ 0) (deg : p.natDegree ≤ n)
    (sign : ∀ v ∈ Ioo (0 : ℝ) a, 0 ≤ p.eval v * (U ℝ n).eval (Y v)) :
    InjOn Y {v | p.eval v = 0} ∧ p.natDegree = n := by
  have sub : levels n ⊆ p.roots.toFinset.image Y := by
    intro c hc
    have b := interior_level hc
    obtain ⟨l,h,t⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT ha : ∀ᶠ v in 𝓝[>] 0, v ∈ Ioo 0 a)
      (e0.eventually (Ioi_mem_nhds b.2))).exists
    obtain ⟨r,k,u⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT h.2 : ∀ᶠ v in 𝓝[<] a, v ∈ Ioo l a)
      (ea.eventually (Iio_mem_nhds b.1))).exists
    obtain ⟨v,_,z,e⟩ := passage cy hc sign h.1 k.2 k.1 t u
    exact Finset.mem_image.mpr ⟨v,Multiset.mem_toFinset.mpr ((mem_roots nz).mpr z),e⟩
  have l := Finset.card_le_card sub
  rw [level_count] at l
  have h := p.roots.toFinset_card_le.trans (card_roots' p)
  have e := Finset.card_image_le (s := p.roots.toFinset) (f := Y)
  have inj := Finset.injOn_of_card_image_eq (le_antisymm e (h.trans (deg.trans l)))
  refine ⟨inj.mono ?_,le_antisymm deg (l.trans (e.trans h))⟩
  exact fun _ hv => Multiset.mem_toFinset.mpr ((mem_roots nz).mpr hv)

/-- A single reversed crossing is an obstruction to every polynomial
of the allowed degree. It need not be a Chebyshev multiplier. -/
theorem obstruction {u v : ℝ} (cy : ContinuousOn Y (Ioo 0 a))
    (e0 : Tendsto Y (𝓝[>] 0) (𝓝 1)) (ea : Tendsto Y (𝓝[<] a) (𝓝 (-1)))
    (hc : c ∈ levels n) (hu : 0 < u) (hv : v < a) (h : u < v)
    (lo : Y u < c) (hi : c < Y v)
    (nz : p ≠ 0) (deg : p.natDegree ≤ n) :
    ¬ ∀ t ∈ Ioo (0 : ℝ) a, 0 ≤ p.eval t * (U ℝ n).eval (Y t) := by
  intro sign
  have b := interior_level hc
  obtain ⟨l,k,t⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hu : ∀ᶠ t in 𝓝[>] 0, t ∈ Ioo 0 u)
    (e0.eventually (Ioi_mem_nhds b.2))).exists
  obtain ⟨r,j,z⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT hv : ∀ᶠ t in 𝓝[<] a, t ∈ Ioo v a)
    (ea.eventually (Iio_mem_nhds b.1))).exists
  obtain ⟨x,hx,px,yx⟩ := passage cy hc sign k.1 (h.trans hv) k.2 t lo
  obtain ⟨y,hy,py,yy⟩ := passage cy hc sign (hu.trans h) j.2 j.1 hi z
  have i := (root_injective ((hu.trans h).trans hv) cy e0 ea nz deg sign).1
  exact (hx.2.trans_lt (h.trans_le hy.1)).ne (i px py (yx.trans yy.symm))

end Cut

end Zitter.BubbleChain
