/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.StrictSlab
import Zitter.SpinContrast
import Zitter.ShiftGradient
import Zitter.ClockHarmonics

/-!
# Electric field of a rigid relative phase

Multiplication by the squared imaginary sector overlap and
density reduces the electric field to a constant plus one
harmonic. Gauss's law forces that overlap to vanish on every
open time interval obeying the clock law.
-/
noncomputable section
namespace Zitter.SelfField
open MeasureTheory Set Filter Topology
open CorrelationCircle
private abbrev Col := Fin 4 → ℂ
private abbrev Spinor := Spacetime → Col
private abbrev Pot := Spacetime → Spacetime

variable {ψ : Spinor} {a : Pot} {q m P : ℝ}

private abbrev β₀ := CorrelationCircle.B
variable {c d b : ℝ}
variable {x : Spacetime}
variable {t r : ℝ} {y : Space}

private abbrev Z (ψ : Spinor) (x : Spacetime) := sectorOverlap (ψ x)
private abbrev S (ψ : Spinor) (x : Spacetime) := (Z ψ x).im
private abbrev R (ψ : Spinor) (x : Spacetime) := (Z ψ x).re
private abbrev ρ (ψ : Spinor) (x : Spacetime) := waveCurrent (ψ x) 0
private abbrev W (d : ℝ) (ψ : Spinor) (i : Fin 3) (x : Spacetime) :=
  4*d * S ψ x * displacementFlux i (ψ x) + (2*d * R ψ x) * waveCurrent (ψ x) i.succ

private theorem displacement_rate_pair (u : Col) (b d : ℝ) (i : Fin 3) :
    columnPair u ((K i).mulVec ((-Complex.I) • (b • u + d • β₀.mulVec u))) =
      d * waveCurrent u i.succ := by
  have e : currentMatrix i.succ = A i := by rw [current_entries]; fin_cases i <;> rfl
  have h : (-Complex.I) • (K i).mulVec (β₀.mulVec u) = (A i).mulVec u := by
    have z : A i * β₀ = -(β₀ * A i) := standard_relations.anti _ _ (Fin.succ_ne_zero i)
    rw [K, Matrix.smul_mulVec, smul_smul, neg_mul_neg, Complex.I_mul_I, neg_one_smul,
      Matrix.mulVec_mulVec, mul_assoc, z, mul_neg, ← mul_assoc, show β₀ * β₀ = 1 from
      standard_relations.square 0, one_mul, Matrix.neg_mulVec, neg_neg]
  have g : columnPair ((-Complex.I) • (K i).mulVec u) u = 0 := by
    rw [columnPair_swap, columnPair, dotProduct_smul]
    simp [real_quadratic (K i) u (displacement_adjoint i u u)]
  rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_add,
    smul_comm (-Complex.I) b, smul_comm (-Complex.I) d, h, columnPair_swap, columnPair_add,
    columnPair_smul, columnPair_smul, g, mul_zero, zero_add, columnPair_swap, columnPair,
    ← e, current_entry]

/-- The two quadratures are the spatial current and twice the
Dirac displacement. Both identities are pointwise. -/
theorem rate_displacement (hψ : ContDiff ℝ 1 ψ)
    (p : kineticColumn q a ψ 0 x = c • ψ x + d • β₀.mulVec (ψ x)) (i : Fin 3) :
    firstD (fun z => displacementFlux i (ψ z)) 0 x = d * waveCurrent (ψ x) i.succ := by
  have h := displacement_line i (first_line (hψ.differentiable one_ne_zero) x 0)
  simp only [zero_smul, add_zero, rate_velocity p, displacement_rate_pair] at h
  exact (first_line (((displacementFlux_smooth i).comp hψ).differentiable one_ne_zero) x 0).unique h

theorem overlap_parts (hψ : Differentiable ℝ ψ) (p : kineticColumn q a ψ 0 (slice t y) =
      c • ψ (slice t y) + d • β₀.mulVec (ψ (slice t y))) :
    HasDerivAt (fun s => S ψ (slice s y)) (2*d * R ψ (slice t y)) t ∧
    HasDerivAt (fun s => R ψ (slice s y)) (-(2*d) * S ψ (slice t y)) t := by
  have z := overlap_line hψ p
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t z
  have k := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t z
  simpa [Function.comp_def, mul_assoc, S, R, Z] using And.intro h k

theorem clock_density_fixed (hψ : ContDiff ℝ 1 ψ)
    (rate : ∀ y : Spacetime, y 0 ∈ Ioo 0 P → ∃ c : ℝ,
      kineticColumn q a ψ 0 y = c • ψ y + d • β₀.mulVec (ψ y))
    (ht : t ∈ Ioo 0 P) (hr : r ∈ Ioo 0 P) (y : Space) :
    ρ ψ (slice t y) = ρ ψ (slice r y) := by
  apply interval_static (f := fun s => ρ ψ (slice s y)) _ ht hr
  intro s hs
  obtain ⟨k, p⟩ := rate (slice s y) hs
  have e := slice_time (((smooth_current 0).comp hψ).differentiable one_ne_zero) s y
  simp only [Function.comp_def] at e
  rwa [rate_density hψ p] at e

theorem clock_wronskian (hψ : ContDiff ℝ 1 ψ)
    (rate : ∀ y : Spacetime, y 0 ∈ Ioo 0 P → ∃ c : ℝ,
      kineticColumn q a ψ 0 y = c • ψ y + d • β₀.mulVec (ψ y))
    (ht : t ∈ Ioo 0 P) (hr : r ∈ Ioo 0 P) (y : Space) (i : Fin 3) :
    W d ψ i (slice t y) = W d ψ i (slice r y) := by
  apply interval_static (f := fun s => W d ψ i (slice s y)) _ ht hr
  intro s hs
  obtain ⟨k, p⟩ := rate (slice s y) hs
  obtain ⟨hi, hv⟩ := overlap_parts (hψ.differentiable one_ne_zero) p
  have j := slice_time (((smooth_current i.succ).comp hψ).differentiable one_ne_zero) s y
  have l := slice_time (((displacementFlux_smooth i).comp hψ).differentiable one_ne_zero) s y
  simp only [Function.comp_def] at j l
  rw [rate_current hψ p] at j
  rw [rate_displacement hψ p] at l
  have z := ((hi.const_mul (4*d)).mul l).add ((hv.const_mul (2*d)).mul j)
  convert z using 1
  ring

variable {g : Spacetime → ℝ}

private theorem smooth_S (hψ : ContDiff ℝ 2 ψ) : ContDiff ℝ 1 (S ψ) :=
  Complex.imCLM.contDiff.comp ((sectorOverlap_smooth.comp hψ).of_le (by decide))

private theorem smooth_R (hψ : ContDiff ℝ 2 ψ) : ContDiff ℝ 1 (R ψ) :=
  Complex.reCLM.contDiff.comp ((sectorOverlap_smooth.comp hψ).of_le (by decide))

private theorem fixed_deriv (hg : ContDiff ℝ 1 g)
    (fixed : ∀ s ∈ Ioo 0 P, ∀ r ∈ Ioo 0 P, ∀ y, g (slice s y) = g (slice r y))
    (ht : t ∈ Ioo 0 P) (y : Space) : firstD g 0 (slice t y) = 0 := by
  have e : (fun s => g (slice s y)) =ᶠ[𝓝 t] fun _ => g (slice t y) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact fixed s hs t ht y
  exact (slice_time (hg.differentiable one_ne_zero) t y).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq e)

private theorem shifted_field (eq : DiracMatrixA m 1 q a ψ)
    (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 2 ψ)
    (rate : ∀ y : Spacetime, y 0 ∈ Ioo 0 P → ∃ c : ℝ,
      kineticColumn q a ψ 0 y = c • ψ y + d • β₀.mulVec (ψ y))
    (hg : ContDiff ℝ 1 g)
    (hp : ∀ z : Spacetime, z 0 ∈ Ioo 0 P → ∀ c : ℝ, kineticColumn q a ψ 0 z =
      c • ψ z + d • β₀.mulVec (ψ z) → g z = c * S ψ z)
    (fixed : ∀ s ∈ Ioo 0 P, ∀ r ∈ Ioo 0 P, ∀ y, g (slice s y) = g (slice r y))
    (ht : t ∈ Ioo 0 P) (y : Space) (i : Fin 3) :
    (q * ρ ψ (slice t y) * S ψ (slice t y)) ^ 2 * strength a i.succ 0 (slice t y) =
      q * ρ ψ (slice t y) * (g (slice t y) * W d ψ i (slice t y) +
        ρ ψ (slice t y) * (g (slice t y) * pd (fun z => S ψ (slice t z)) i y -
          S ψ (slice t y) * pd (fun z => g (slice t z)) i y)) := by
  have hs := smooth_S hψ
  have l : ∀ᶠ z in 𝓝 (slice t y), ∃ k : ℝ, kineticColumn q a ψ 0 z =
      k • ψ z + d • β₀.mulVec (ψ z) ∧ g z = k * S ψ z := by
    have v : Continuous (fun z : Spacetime => z 0) := continuous_apply _
    have p : ∀ᶠ z in 𝓝 (slice t y), z 0 ∈ Ioo 0 P :=
      v.continuousAt (isOpen_Ioo.mem_nhds ht)
    filter_upwards [p] with z hz
    obtain ⟨k, wk⟩ := rate z hz
    exact ⟨k, wk, hp z hz k wk⟩
  obtain ⟨k, p, e⟩ := l.self_of_nhds
  have j := weighted_projection eq ha hψ hs hg l p e i
  have hd := (slice_time (hs.differentiable one_ne_zero) t y).unique
    (overlap_parts (hψ.differentiable (by decide)) p).1
  rw [hd, fixed_deriv hg fixed ht y] at j
  rw [pd_slice (hs.differentiable one_ne_zero), pd_slice (hg.differentiable one_ne_zero), e]
  unfold W ρ
  unfold firstD at j
  linear_combination q * waveCurrent (ψ (slice t y)) 0 * S ψ (slice t y) * j

open Real

private theorem on_arc (hr : r ∈ Ioo 0 P) (d : ℝ) :
    ∀ᶠ u in 𝓝 (0 : ℝ), r + u/(2*d) ∈ Ioo 0 P := by
  have h : Continuous (fun u : ℝ => r + u/(2*d)) := by fun_prop
  exact h.continuousAt (isOpen_Ioo.mem_nhds (by simpa))

private theorem sine_turn (hψ : Differentiable ℝ ψ)
    (rate : ∀ y : Spacetime, y 0 ∈ Ioo 0 P → ∃ c : ℝ,
      kineticColumn q a ψ 0 y = c • ψ y + d • β₀.mulVec (ψ y))
    (hd : d ≠ 0) (hr : r ∈ Ioo 0 P) {u : ℝ} (ht : r + u/(2*d) ∈ Ioo 0 P) (y : Space) :
    S ψ (slice (r + u/(2*d)) y) = cos u * S ψ (slice r y) + sin u * R ψ (slice r y) := by
  have h := overlap_turn hψ rate ht hr y
  rw [show 2*d * (r + u / (2*d) - r) = u by field_simp; ring] at h
  rw [S, Z, h, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private theorem affine_field (eq : DiracMatrixA m 1 q a ψ)
    (ha : ContDiff ℝ 1 a) (hψ : ContDiff ℝ 2 ψ)
    (rate : ∀ y : Spacetime, y 0 ∈ Ioo 0 P → ∃ c : ℝ,
      kineticColumn q a ψ 0 y = c • ψ y + d • β₀.mulVec (ψ y))
    (hd : d ≠ 0) (hr : r ∈ Ioo 0 P) (i : Fin 3) :
    ∃ A B C : Space → ℝ, ∀ᶠ u in 𝓝 0, ∀ y,
      (cos u * (q * ρ ψ (slice r y) * S ψ (slice r y)) +
        sin u * (q * ρ ψ (slice r y) * R ψ (slice r y))) ^ 2 *
          strength a i.succ 0 (slice (r + u/(2*d)) y) =
        A y + cos u * B y + sin u * C y := by
  obtain ⟨g,hg,hp,fixed⟩ := smooth_shifted_overlap eq ha hψ rate
  let n y := ρ ψ (slice r y)
  let b y := g (slice r y)
  let v y := S ψ (slice r y)
  let w y := R ψ (slice r y)
  let J (f : Space → ℝ) (y : Space) := q * n y ^ 2 * (b y * pd f i y - f y * pd b i y)
  have hv : Differentiable ℝ v := ((smooth_S hψ).comp (smooth_slice r)).differentiable one_ne_zero
  have hw : Differentiable ℝ w := ((smooth_R hψ).comp (smooth_slice r)).differentiable one_ne_zero
  have diff : ContDiff ℝ 1 ψ := hψ.of_le (by decide)
  refine ⟨fun y => q * n y * (b y * W d ψ i (slice r y)), J v, J w, ?_⟩
  filter_upwards [on_arc hr d] with u ht y
  let t := r + u / (2*d)
  have z := shifted_field eq ha hψ rate hg hp fixed ht y i
  have wr : W d ψ i (slice t y) = W d ψ i (slice r y) :=
    clock_wronskian diff rate ht hr y i
  have nn : ρ ψ (slice t y) = n y := clock_density_fixed diff rate ht hr y
  have be : (fun x => g (slice t x)) = b := funext (fixed _ ht _ hr)
  have se : (fun x => S ψ (slice t x)) = fun x => cos u * v x + sin u * w x :=
    funext (sine_turn (hψ.differentiable (by decide)) rate hd hr ht)
  rw [wr, nn, be, se, pd_linear_trig hv hw, show g (slice t y) = b y from congrFun be y,
    show S ψ (slice t y) = cos u * v y + sin u * w y from congrFun se y] at z
  change (cos u * (q * n y * v y) + sin u * (q * n y * w y)) ^ 2 *
    strength a i.succ 0 (slice t y) = _
  unfold J
  linear_combination z

/-- Any nonzero constant relative rate, with arbitrary common shift,
forces orthogonality of the two two-component columns throughout
the interval. There is no lower bound on its duration and no decay,
return, positivity of energy or normalization hypothesis. -/
theorem relative_clock_orthogonal (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hq : q ≠ 0)
    (hd : d ≠ 0)
    (rate : ∀ y : Spacetime, y 0 ∈ Ioo 0 P → ∃ c : ℝ,
      kineticColumn q a ψ 0 y = c • ψ y + d • β₀.mulVec (ψ y))
    (hr : r ∈ Ioo 0 P) (y : Space) :
    sectorOverlap (ψ (slice r y)) = 0 := by
  by_cases zero : waveCurrent (ψ (slice r y)) 0 = 0
  · rw [density_zero zero]
    simp [sectorOverlap]
  let F i u z := strength a (Fin.succ i) 0 (slice (r + u/(2*d)) z)
  let n z := ρ ψ (slice r z)
  have diff : ContDiff ℝ 1 ψ := hψ.of_le (by decide)
  have hn : Differentiable ℝ n :=
    ((smooth_current 0).comp (diff.comp (smooth_slice r))).differentiable one_ne_zero
  have hu := (differentiable_const q).mul hn
  have hv := hu.mul (((smooth_S hψ).comp (smooth_slice r)).differentiable one_ne_zero)
  have hw := hu.mul (((smooth_R hψ).comp (smooth_slice r)).differentiable one_ne_zero)
  have he (i u) : Differentiable ℝ (F i u) :=
    ((smooth_strength ha i.succ 0).comp (smooth_slice _)).differentiable one_ne_zero
  have div : ∀ᶠ u in 𝓝 0, ∑ i, pd (F i u) i y = -(q * n y) := by
    filter_upwards [on_arc hr d] with u ht
    have e : waveCurrent (ψ (slice (r + u/(2*d)) y)) 0 = n y :=
      clock_density_fixed diff rate ht hr y
    unfold F
    rw [gauss_slice src ha, e]
  have nz : q * n y ≠ 0 := mul_ne_zero hq zero
  obtain ⟨hi,hr⟩ := gauss_harmonic hv hw he
    (affine_field eq (ha.of_le (by decide)) hψ rate hd hr) (neg_ne_zero.mpr nz) div
  exact Complex.ext ((mul_eq_zero.mp hr).resolve_left nz) ((mul_eq_zero.mp hi).resolve_left nz)

/-- In particular a rigid relative rate 2m would require an
everywhere lightlike or zero current at every time in the interval. -/
theorem relative_clock_null (eq : DiracMatrixA m 1 q a ψ) (src : MaxwellSource q a ψ)
    (ha : ContDiff ℝ 2 a) (hψ : ContDiff ℝ 2 ψ) (hq : q ≠ 0)
    (hm : m ≠ 0)
    (rate : ∀ y : Spacetime, y 0 ∈ Ioo 0 P → ∃ c : ℝ,
      kineticColumn q a ψ 0 y = c • ψ y + m • β₀.mulVec (ψ y))
    (ht : t ∈ Ioo 0 P) (y : Space) :
    Q (waveCurrent (ψ (slice t y))) = 0 := by
  have hs := relative_clock_scalar eq src ha hψ hq hm (clock_local (x := slice t y) rate ht)
  have h := relative_clock_orthogonal eq src ha hψ hq hm rate ht y
  rw [current_square, hs]
  unfold sectorOverlap at h
  rw [h]
  simp

end Zitter.SelfField
