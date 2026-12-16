/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.WickTriangle
import Zitter.EuclideanRadius
import Zitter.VertexRadial

/-!
# Finite four-momentum cutoff for the unsymmetrized Euclidean vertex

The physics input is the Wick-rotated order-e² triangular diagram in
Feynman parameters. Integrate over a Euclidean ball around the shifted
origin, with no angular reduction in the definition. The result contains
the same kernel as the radial formulation times a cutoff factor.
-/

noncomputable section
namespace Zitter.Vertex
open Real Set MeasureTheory Metric

variable {n : ℕ} {C : Fin 4 → SpinMatrix n} {m t w : ℝ} {p k : Spacetime}

/-- Raw loop on the four-ball. l is the shifted Euclidean loop momentum. -/
def cutoffVertex (R : ℝ) (A : Fin 4 → SpinMatrix n) (m e2 w : ℝ) (p k : Spacetime) :=
  -e2 / (2*π)^4 * ∫ v : ℝ in Ioo 0 1, ∫ r : ℝ in Ioo 0 1, 2*r *
    ∫ l in ball (0 : FourSpace) R,
      (1 / (‖l‖^2 + offset m (Q (k-p)) w (r*v) (r*(1-v)))^3) *
      readShell A m p k (wickTriangle A m p k (center p k (r*v) (r*(1-v))) l)

/-- The exact reduced integrand in the presence of a finite radial cutoff. -/
def regulated (R m t w v r : ℝ) :=
  vectorKernel m t w v r * retained R (offset m t w (r*v) (r*(1-v)))

/-- Integration over all loop directions and radii in the finite ball.
The factor 1/(4π²) is a conclusion. -/
theorem cutoff_kernel (h : Relativistic C m) (hm : 0 < m) (hp : Q p = m ^ 2)
    (hk : Q k = m ^ 2) (hn : 0 < n) (ht : Q (k - p) < 0)
    {R : ℝ} (hR : 0 ≤ R) (e2 : ℝ) (hw : 0 ≤ w) :
    cutoffVertex R (gammaOf C) m e2 w p k =
      e2 / (4*π^2) * ∫ v : ℝ in Ioo 0 1, ∫ r : ℝ in Ioo 0 1,
        regulated R m (Q (k-p)) w v r := by
  have eq : e2 / (4*π^2) = -e2 / (2*π)^4 * (-4*π^2) := by
    have := pi_pos
    field_simp
    ring
  rw [cutoffVertex, eq, mul_assoc, ← integral_const_mul (-4*π^2)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo ?_
  intro v hv
  dsimp only
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo ?_
  intro r hr
  let d := offset m (Q (k-p)) w (r*v) (r*(1-v))
  have hd : 0 < d := by
    unfold d
    rw [offset_square]
    exact offset_pos hm.ne' ht.le hw (Ioo_subset_Icc_self hv) (Ioo_subset_Ioc_self hr)
  have f : Continuous (fun u : ℝ => 1/(u^2+d)^3) := by fun_prop (disch := intro; positivity)
  dsimp only
  rw [wick_cancel h hm.ne' hp hk hn ht _ _ _ f, four_ball hR hd, regulated, vectorKernel,
    ← offset_square]
  unfold d
  field_simp
  ring

private lemma unit_int {f : ℝ → ℝ} (mf : Measurable f)
    (b : ∀ x ∈ Ioo (0 : ℝ) 1, f x ∈ Icc 0 1) :
    IntegrableOn f (Ioo 0 1) := by
  apply (integrableOn_const (s := Ioo (0 : ℝ) 1) (C := (1 : ℝ)) (by simp)).mono'
    mf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact (Real.norm_of_nonneg (b _ hx).1).trans_le (b _ hx).2

private lemma unit_outer {f : ℝ → ℝ → ℝ} (mf : Measurable (Function.uncurry f))
    (b : ∀ v ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) 1, f v r ∈ Icc 0 1) :
    IntegrableOn (fun v => ∫ r : ℝ in Ioo 0 1, f v r) (Ioo 0 1) := by
  apply unit_int (mf.stronglyMeasurable.integral_prod_right
    (ν := volume.restrict (Ioo 0 1))).measurable
  intro v hv
  have c : Measurable (f v) := mf.comp (measurable_const.prodMk measurable_id)
  have e : (∫ _ : ℝ in Ioo 0 1, (1 : ℝ)) = 1 := by simp
  exact ⟨setIntegral_nonneg measurableSet_Ioo (fun _ hr => (b _ hv _ hr).1),
    (setIntegral_mono_on (unit_int c (b v hv)) (integrableOn_const (by simp)) measurableSet_Ioo
      (fun _ hr => (b _ hv _ hr).2)).trans_eq e⟩

private lemma square_mono {f g : ℝ → ℝ → ℝ} (mf : Measurable (Function.uncurry f))
    (mg : Measurable (Function.uncurry g))
    (b : ∀ v ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ f v r ∧ f v r ≤ g v r ∧ g v r ≤ 1) :
    (∫ v : ℝ in Ioo 0 1, ∫ r : ℝ in Ioo 0 1, f v r) ≤
      ∫ v : ℝ in Ioo 0 1, ∫ r : ℝ in Ioo 0 1, g v r := by
  have l (v : ℝ) (hv : v ∈ Ioo 0 1) (r : ℝ) (hr : r ∈ Ioo 0 1) : f v r ∈ Icc 0 1 := by
    obtain ⟨p,q,u⟩ := b v hv r hr
    exact ⟨p,q.trans u⟩
  have u (v : ℝ) (hv : v ∈ Ioo 0 1) (r : ℝ) (hr : r ∈ Ioo 0 1) : g v r ∈ Icc 0 1 := by
    obtain ⟨p,q,a⟩ := b v hv r hr
    exact ⟨p.trans q,a⟩
  apply setIntegral_mono_on (unit_outer mf l) (unit_outer mg u) measurableSet_Ioo
  intro v hv
  have a : Measurable (f v) := mf.comp (measurable_const.prodMk measurable_id)
  have c : Measurable (g v) := mg.comp (measurable_const.prodMk measurable_id)
  exact setIntegral_mono_on (unit_int a (l v hv)) (unit_int c (u v hv))
    measurableSet_Ioo (fun _ hr => (b v hv _ hr).2.1)

/-- Pointwise bounds uniform in both Feynman parameters. -/
theorem regulated_range {v r : ℝ} (hm : 0 < m) (ht : t ≤ 0) (hw : 0 ≤ w)
    (hv : v ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) (R : ℝ) :
    let f := vectorKernel m t w v r
    let g := regulated R m t w v r
    0 ≤ retained R (m^2-t+w)*f ∧ retained R (m^2-t+w)*f ≤ g ∧ g ≤ f ∧ f ≤ 1 := by
  have d := offset_pos hm.ne' ht hw (Ioo_subset_Icc_self hv) (Ioo_subset_Ioc_self hr)
  have a := sub_pos.mpr hr.2
  have p := hr.1
  have u : 0 ≤ r^2*(-t)*v*(1-v) := by
    have i := hv.1
    have j := sub_pos.mpr hv.2
    have x := neg_nonneg.mpr ht
    positivity
  have l : r^2*((-t)*v*(1-v)) ≤ -t := by
    have e : 0 ≤ v*(1-v) := mul_nonneg hv.1.le (sub_nonneg.mpr hv.2.le)
    have k : v*(1-v) ≤ 1 := by nlinarith [hv.1,hv.2]
    have h : r^2 ≤ 1 := by nlinarith [hr.1,hr.2]
    rw [mul_assoc (-t)]
    exact (mul_le_of_le_one_left (mul_nonneg (neg_nonneg.mpr ht) e) h).trans
      (mul_le_of_le_one_right (neg_nonneg.mpr ht) k)
  have hi : r^2*(m^2-t*v*(1-v))+(1-r)*w ≤ m^2-t+w := by
    linarith [mul_le_of_le_one_left (sq_nonneg m) (show r^2 ≤ 1 by nlinarith [hr.1,hr.2]),
      mul_nonneg hr.1.le hw]
  have f : 0 ≤ vectorKernel m t w v r := div_nonneg (by positivity) d.le
  have e : vectorKernel m t w v r ≤ 1 := by
    rw [vectorKernel, div_le_one d]
    linarith [mul_nonneg a.le hw, show 0 ≤ m^2*r^3 by positivity]
  dsimp only [regulated]
  rw [offset_square, mul_comm (vectorKernel m t w v r)]
  exact ⟨mul_nonneg (retained_range R (d.trans_le hi)).1 f,
    mul_le_mul_of_nonneg_right (retained_mono R d hi) f,
    mul_le_of_le_one_left f (retained_range R d).2, e⟩

/-- Rigorous finite-cutoff uncertainty relative to the uncut vertex.
The lower fraction tends to one as the radius increases. -/
theorem cutoff_band (h : Relativistic C m) (hm : 0 < m) (hp : Q p = m ^ 2)
    (hk : Q k = m ^ 2) (hn : 0 < n) (ht : Q (k - p) < 0)
    {R e2 : ℝ} (hR : 0 ≤ R) (he : 0 ≤ e2) (hw : 0 ≤ w) :
    let a := vertexIntegral (gammaOf C) m e2 w p k
    cutoffVertex R (gammaOf C) m e2 w p k ∈ Icc (retained R (m^2-Q (k-p)+w) * a) a := by
  dsimp only
  rw [cutoff_kernel h hm hp hk hn ht hR _ hw, vertex_kernel h hm.ne' hp hk hn ht _ hw]
  simp_rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  let A := retained R (m^2-Q (k-p)+w)
  let f := vectorKernel m (Q (k-p)) w
  let g := regulated R m (Q (k-p)) w
  have mf : Measurable (Function.uncurry f) := by unfold Function.uncurry f vectorKernel; fun_prop
  have mg : Measurable (Function.uncurry g) := by
    unfold Function.uncurry g regulated retained vectorKernel offset
    fun_prop
  have c : 0 ≤ e2/(4*π^2) := by positivity
  constructor
  · rw [mul_left_comm, ← integral_const_mul A]
    simp_rw [← integral_const_mul A]
    apply mul_le_mul_of_nonneg_left _ c
    exact square_mono (f := fun v r => A * f v r) (measurable_const.mul mf) mg fun v hv r hr => by
      obtain ⟨a,b,j,k⟩ := regulated_range hm ht.le hw hv hr R
      exact ⟨a,b,j.trans k⟩
  · apply mul_le_mul_of_nonneg_left _ c
    exact square_mono mg mf fun v hv r hr => by
      obtain ⟨a,b,j,k⟩ := regulated_range hm ht.le hw hv hr R
      exact ⟨a.trans b,j,k⟩

end Zitter.Vertex
