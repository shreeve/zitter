/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.ChainSlices

/-!
# Exact dispersion for powers of a massive Cauchy transform

Take the common height parameter to zero from above on both sides of
the separated product identity. The result is a single absolutely
integrable, generally signed density on the inverse mass interval.
No dispersion ansatz for a power is needed.
-/

noncomputable section
namespace Zitter.BubbleChain
open Real Set MeasureTheory Filter Topology MassScale ElectronLoop

namespace Cut


variable {f : ℝ → ℝ} {t K : ℝ}

theorem point_limit (t : ℝ) (k : ℕ) :
    Tendsto (fun ε => point t ε k) (𝓝[>] 0) (𝓝 (-(t : ℂ))) := by
  have a : Continuous (fun ε => point t ε k) := by unfold point; fun_prop
  simpa [point] using a.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds :
    𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))

private theorem dominated {G : ℝ → ℝ → ℂ} {g : ℝ → ℂ} {B : ℝ → ℝ}
    (ht : 0 < t) (k : ℕ) (mg : ∀ ε, Measurable (G ε))
    (hi : IntegrableOn B (Icc 0 1))
    (bound : ∀ ε > 0, ∀ v ∈ Ioo (0 : ℝ) 1, ‖G ε v‖ ≤ B v)
    (lim : ∀ v ∈ Ioo (0 : ℝ) 1, Tendsto (fun ε => G ε v) (𝓝[>] 0) (𝓝 (g v))) :
    Tendsto (fun ε => ∫ v in Icc (0 : ℝ) 1, G ε v / (v - point t ε k))
      (𝓝[>] 0) (𝓝 (∫ v in Icc (0 : ℝ) 1, g v / (v + (t : ℂ)))) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun v => B v / t) ?_
    ?_ (hi.div_const _) ?_
  · exact Eventually.of_forall fun ε => ((mg ε).div (by fun_prop)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε he
    filter_upwards [interior_ae] with v hv
    rw [norm_div]
    have h := bound ε he v hv
    exact div_le_div₀ ((norm_nonneg _).trans h) h ht (point_floor t hv.1.le ε k)
  filter_upwards [interior_ae] with v hv
  have a := (point_limit t k).const_sub (v:ℂ)
  rw [sub_neg_eq_add] at a
  exact (lim v hv).div a (by exact_mod_cast (add_pos hv.1 ht).ne')

private theorem measured (hf : Continuous f) (s : Finset ℕ) (k : ℕ) (t ε : ℝ) :
    Measurable (slice f (point t ε) s k) := by
  unfold slice
  refine (Complex.continuous_ofReal.comp hf).measurable.mul (Finset.measurable_prod _
    fun j _ => ?_)
  exact (cauchy_meas hf).comp (by fun_prop)

variable (hf : Continuous f) (hk : 0 ≤ K)
  (b : ∀ u ∈ Icc (0 : ℝ) 1, |f u| ≤ K)
  (modulus : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |f u - f v| ≤ K * √|u - v|)

include hf b in
private theorem left_limit (ht : 0 < t) (n : ℕ) :
    Tendsto (fun ε => ∏ j ∈ Finset.range n, cauchy f (point t ε j)) (𝓝[>] 0)
      (𝓝 (cauchy f (-(t : ℂ)) ^ n)) := by
  have p (j : ℕ) : Tendsto (fun ε => cauchy f (point t ε j)) (𝓝[>] 0)
      (𝓝 (cauchy f (-(t : ℂ)))) := by
    simp only [cauchy, sub_neg_eq_add]
    refine dominated (G := fun _ u => (f u : ℂ)) (g := fun u => (f u : ℂ))
      (B := fun _ => K) ht j (fun _ => (Complex.continuous_ofReal.comp hf).measurable)
      (integrableOn_const (by simp)) ?_ (fun _ _ => tendsto_const_nhds)
    intro _ _ u hu
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact b u (Ioo_subset_Icc_self hu)
  simpa using tendsto_finsetProd (Finset.range n) (fun j _ => p j)

include hf hk b modulus in
private theorem right_limit (ht : 0 < t) (s : Finset ℕ) :
    Tendsto (fun ε => ∑ k ∈ s, ∫ v in Icc (0 : ℝ) 1,
        slice f (point t ε) s k v / (v - point t ε k)) (𝓝[>] 0)
      (𝓝 (∑ k ∈ s, ∫ v in Icc (0 : ℝ) 1, rim f s k v / (v + (t : ℂ)))) := by
  refine tendsto_finsetSum s fun k _ => dominated
    (G := fun ε => slice f (point t ε) s k) (g := rim f s k) ht k
    (measured hf s k t) ((envelope_int hk (s.erase k).card).const_mul K)
    (fun _ he _ hv => slice_bound hf hk b modulus hv he t s k)
    (fun _ hv => slice_limit hf hk modulus hv t s k)

include hf hk b modulus in
theorem power_formula (ht : 0 < t) {n : ℕ} (hn : 0 < n) :
    cauchy f (-(t : ℂ)) ^ n =
      ∑ k ∈ Finset.range n, ∫ v in Icc (0 : ℝ) 1,
        rim f (Finset.range n) k v / (v + (t : ℂ)) := by
  apply tendsto_nhds_unique _ (right_limit hf hk b modulus ht (Finset.range n))
  refine (left_limit hf b ht n).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact split_product hf (Finset.nonempty_range_iff.mpr hn.ne')
    (fun j _ v hv => away ht hv.1 ε j)
    (fun _ _ _ _ e => separated hε e t)

/-- The real density representing a power of the respective transform.
The individual terms in this sum need not be positive. -/
def signed (f : ℝ → ℝ) (n : ℕ) (v : ℝ) :=
  ∑ k ∈ Finset.range n, (rim f (Finset.range n) k v).re

theorem signed_meas (n : ℕ) (h : Continuous f) : Measurable (signed f n) := by
  unfold signed
  exact Finset.measurable_sum _ fun k _ => (rim_meas h _ k).re

include hf hk b modulus in
theorem signed_int (n : ℕ) : IntegrableOn (signed f n) (Icc 0 1) :=
  integrable_finsetSum _ fun k _ => (rim_int hf hk b modulus _ k).re

theorem divided_int {F : ℝ → ℂ} (ht : 0 < t) (h : IntegrableOn F (Icc 0 1)) :
    IntegrableOn (fun v : ℝ => F v / (v+(t : ℂ))) (Icc 0 1) := by
  have a : Measurable (fun v : ℝ => ((v : ℂ) + t)⁻¹) := by fun_prop
  refine (h.norm.div_const t).mono' ?_ ?_
  · simp only [div_eq_mul_inv]
    exact h.aestronglyMeasurable.mul a.aestronglyMeasurable
  filter_upwards [interior_ae] with v hv
  rw [norm_div, ← Complex.ofReal_add, Complex.norm_real, Real.norm_of_nonneg
    (add_pos hv.1 ht).le]
  exact div_le_div_of_nonneg_left (norm_nonneg _) ht (le_add_of_nonneg_left hv.1.le)

include hf hk b modulus in
/-- Dispersion relation for every positive integral power of the
Stieltjes transform on the positive real axis. -/
theorem dispersion (ht : 0 < t) {n : ℕ} (hn : 0 < n) :
    (∫ u in Icc (0 : ℝ) 1, f u / (u+t)) ^ n =
      ∫ u in Icc (0 : ℝ) 1, signed f n u / (u+t) := by
  have r (k : ℕ) := divided_int ht (rim_int hf hk b modulus (Finset.range n) k)
  have p := power_formula hf hk b modulus ht hn
  have a : cauchy f (-(t:ℂ)) = ↑(∫ u in Icc (0 : ℝ) 1, f u / (u+t)) := by
    rw [cauchy, ← integral_complex_ofReal]
    simp only [sub_neg_eq_add, Complex.ofReal_div, Complex.ofReal_add]
  rw [a, ← Complex.ofReal_pow, ← integral_finsetSum _ (fun k _ => r k)] at p
  have e := (Complex.reCLM.integral_comp_comm
    (integrable_finsetSum (Finset.range n) (fun k _ => r k)))
  rw [← p] at e
  refine e.symm.trans ?_
  refine setIntegral_congr_fun measurableSet_Icc (fun u _ => ?_)
  simp only [Complex.reCLM_apply, Complex.re_sum, signed, Finset.sum_div,
    ← Complex.ofReal_add, Complex.div_ofReal_re]

end Cut

end Zitter.BubbleChain
