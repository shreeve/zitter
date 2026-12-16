/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.GapSelection

/-!
# Transport of the cutoff and an exact positive example

The coupling in the example is chosen by inversion to make the mass
profile linear. It demonstrates consistency of the assumptions and the
role of a fixed boundary. It has no claim to microscopic origin.
-/

noncomputable section
namespace Zitter.MassScale
open Set Filter Topology Real

variable {a M P : ℝ → ℝ} {L B s : ℝ}

/-- If the squared cutoff and the whole coefficient profile are carried
along, every positive dilation works. Flux has mass dimension three. -/
theorem LadderGap.dilate (h : LadderGap a L B M P) (hs : 0 < s) :
    LadderGap (fun x => a (x / s ^ 2)) (s ^ 2 * L) (s * B)
      (fun x => s * M (x / s ^ 2)) (fun x => s ^ 3 * P (x / s ^ 2)) := by
  have hl := h.cutoff
  have he : s ^ 2 * L / s ^ 2 = L := by field_simp
  have hc : ContinuousOn (fun t => t / s ^ 2) (Icc 0 (s ^ 2 * L)) := by fun_prop
  have hi : MapsTo (fun t => t / s ^ 2) (Icc 0 (s ^ 2 * L)) (Icc 0 L) := by
    intro t ht
    exact ⟨div_nonneg ht.1 (by positivity), (div_le_iff₀ (by positivity)).mpr
      (by simpa only [mul_comm L] using ht.2)⟩
  have ho : MapsTo (fun t => t / s ^ 2) (Ioo 0 (s ^ 2 * L)) (Ioo 0 L) := by
    intro t ht
    exact ⟨div_pos ht.1 (by positivity), (div_lt_iff₀ (by positivity)).mpr
      (by simpa only [mul_comm L] using ht.2)⟩
  refine ⟨by positivity, continuousOn_const.mul (h.mass.comp hc hi),
    continuousOn_const.mul (h.flux.comp hc hi), ?_, ?_, ?_, ?_⟩
  · simp [h.ir]
  · rw [he]
    linear_combination s ^ 3 * h.uv
  · intro x hx
    have hd := (hasDerivAt_id' x).div_const (s ^ 2)
    refine (((h.dm _ (ho hx)).comp x hd).const_mul s).congr_deriv ?_
    dsimp
    have hx' := hx.1
    field_simp
  · intro x hx
    have hd := (hasDerivAt_id' x).div_const (s ^ 2)
    refine (((h.dp _ (ho hx)).comp x hd).const_mul (s ^ 3)).congr_deriv ?_
    dsimp
    have hx' := hx.1
    have h1 : 0 < x / s ^ 2 + M (x / s ^ 2) ^ 2 := by positivity
    have h2 : 0 < x + (s * M (x / s ^ 2)) ^ 2 := by positivity
    field_simp

/-- Dimensionless example with L = 1 and zero bare source. The
coefficient is designed to give M(x) = 1 − x/2. -/
def exampleCoupling (x : ℝ) : ℝ := (x + (1 - x / 2) ^ 2) / (1 - x / 2)

theorem exampleCoupling_pos {x : ℝ} (hx : x ∈ Icc 0 1) :
    0 < exampleCoupling x := by
  have hd : 0 < 1 - x / 2 := by linarith [hx.2]
  have he := hx.1
  unfold exampleCoupling
  positivity

theorem ladder_example :
    LadderGap exampleCoupling 1 0 (fun x => 1 - x / 2) (fun x => -x ^ 2 / 2) where
  cutoff := zero_lt_one
  mass := by fun_prop
  flux := by fun_prop
  ir := by norm_num
  uv := by norm_num
  dm x hx := by
    have hx' := hx.1
    refine (((hasDerivAt_id' x).div_const 2).const_sub 1).congr_deriv ?_
    field_simp
  dp x hx := by
    have hd : 0 < 1 - x / 2 := by linarith [hx.2]
    have hx' := hx.1
    have he : 0 < x + (1 - x / 2) ^ 2 := by positivity
    refine (((hasDerivAt_id' x).fun_pow 2).neg.div_const 2).congr_deriv ?_
    unfold exampleCoupling
    dsimp
    have hz : 0 < 2 - x := by linarith [hx.2]
    field_simp

/-- Every positive profile for this coefficient at any fixed cutoff
has infrared mass Λ, while the zero solution still exists. -/
theorem ladder_example_selects (hs : 0 < s)
    (h : LadderGap (fun x => exampleCoupling (x / s ^ 2)) (s ^ 2) 0 M P)
    (hm : ∀ x ∈ Icc 0 (s ^ 2), 0 < M x) : M 0 = s := by
  have g := ladder_example.dilate hs
  rw [mul_one, mul_zero] at g
  have ht (x : ℝ) (hx : x ∈ Icc 0 (s ^ 2)) : x / s ^ 2 ∈ Icc 0 1 :=
    ⟨div_nonneg hx.1 (by positivity), (div_le_one (by positivity)).mpr hx.2⟩
  have e := h.positive_unique g le_rfl
    (fun t hh => exampleCoupling_pos (ht _ (Ioo_subset_Icc_self hh))) hm
    (fun t hh => mul_pos hs (by linarith [(ht t hh).2]))
  simpa using e (show (0 : ℝ) ∈ Icc 0 (s ^ 2) from ⟨le_rfl, sq_nonneg _⟩)

end Zitter.MassScale
