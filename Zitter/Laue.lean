/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.Belinfante

/-!
# The Laue (virial) obstruction

Can the electron be a self-sustaining electromagnetic structure, a field configuration that holds
itself together? Laue's theorem says no, unless something other than the electromagnetic field
supplies stress.

**The virial theorem** (`laue_virial`). Let `T^{μν}` be a conserved tensor field
(`∂ₜT^{0ν} + ∂ₖT^{kν} = 0`), `C¹`, vanishing outside a fixed compact set `K` at every time. If the
momentum density `T^{0j}` returns to its initial value after a time `P` (as for a periodic
field), then every stress averages to zero: `∫₀ᴾ ∫ T^{ij} = 0`. The proof differentiates
`∫ xᵢ T^{0j}`: by conservation and integration by parts its rate is `∫ T^{ij}`.

**Laue's theorem** (`laue`). If moreover `T` is traceless, `T^{00} = Σₖ T^{kk}`, and its energy
density is non-negative, then `∫₀ᴾ ∫ T^{00} = 0`; energy is conserved (`energy_const`), so the
energy is zero at every time and the energy density vanishes everywhere.

**Maxwell's field** (`maxwell_laue`). Maxwell's tensor (`maxwellT`) is traceless with energy
density `½(E² + B²)`, and Maxwell's vacuum equations conserve it (`maxwellT_conserved`, Poynting's
theorem and momentum conservation, proved). So a localized, periodic, source-free
electromagnetic field is zero. An electromagnetic structure that holds together needs
non-electromagnetic (Poincaré) stresses.

**The hypotheses are needed.** A uniform field solves Maxwell's equations with energy `½` but is
not localized (`maxwell_uniform`, `maxwell_uniform_energy`). A static lump of dust is localized,
conserved and has positive energy, but is not traceless (`laue_needs_traceless`): matter stresses
can hold a localized energy, Maxwell's cannot.

**What this says about Hestenes 2025.** Its §VIII places the electron's mass in the energy of its
field in a polarizable vacuum with permittivity `ε(r)` (Blinder's ansatz). That is not the vacuum
Maxwell field treated here: where `ε` varies, the field alone is not conserved, and the vacuum
medium must carry the balancing stress. The theorem says such stress is required; the paper does
not give it. A point charge is a source, not covered here; for it the same argument says the
field's stress must be balanced by whatever holds the charge.
-/

noncomputable section

namespace Zitter

open MeasureTheory Set

/-! ## Fields on time × space -/

/-- The time derivative `∂ₜF` of a function of time and space, through its derivative on
`ℝ × ℝ³`. -/
def dt (F : ℝ → Space → ℝ) (t : ℝ) (x : Space) : ℝ :=
  fderiv ℝ (fun p : ℝ × Space => F p.1 p.2) (t, x) (1, 0)

/-- A field component is **localized** in the compact set `K`: jointly `C¹` in time and space,
and zero outside `K` at every time. -/
structure Localized (K : Set Space) (F : ℝ → Space → ℝ) : Prop where
  smooth : ContDiff ℝ 1 (fun p : ℝ × Space => F p.1 p.2)
  supp : ∀ t x, x ∉ K → F t x = 0

variable {K : Set Space}

theorem Localized.hasDerivAt {F : ℝ → Space → ℝ} (hF : Localized K F) (t : ℝ) (x : Space) :
    HasDerivAt (fun s => F s x) (dt F t x) t := by
  have hG := ((hF.smooth.differentiable one_ne_zero) (t, x)).hasFDerivAt
  have hl : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : Space)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  exact hG.comp_hasDerivAt t hl

theorem Localized.dt_eq {F : ℝ → Space → ℝ} (hF : Localized K F) {t : ℝ} {x : Space} {d : ℝ}
    (h : HasDerivAt (fun s => F s x) d t) : dt F t x = d :=
  (hF.hasDerivAt t x).unique h

theorem Localized.continuous_dt {F : ℝ → Space → ℝ} (hF : Localized K F) :
    Continuous (fun p : ℝ × Space => dt F p.1 p.2) :=
  (hF.smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem Localized.continuous {F : ℝ → Space → ℝ} (hF : Localized K F) :
    Continuous (fun p : ℝ × Space => F p.1 p.2) :=
  hF.smooth.continuous

theorem Localized.slice {F : ℝ → Space → ℝ} (hF : Localized K F) (t : ℝ) : ContDiff ℝ 1 (F t) :=
  hF.smooth.comp (contDiff_prodMk_right t)

theorem Localized.compact {F : ℝ → Space → ℝ} (hF : Localized K F) (hK : IsCompact K) (t : ℝ) :
    HasCompactSupport (F t) :=
  HasCompactSupport.intro hK fun x hx => hF.supp t x hx

theorem Localized.dt_supp {F : ℝ → Space → ℝ} (hF : Localized K F) (t : ℝ) {x : Space}
    (hx : x ∉ K) : dt F t x = 0 := by
  apply hF.dt_eq
  have : (fun s => F s x) = fun _ => 0 := funext fun s => hF.supp s x hx
  rw [this]; exact hasDerivAt_const t 0

/-- A continuous function on time × space that vanishes outside `K` is integrable on every time
slab. -/
theorem integrable_slab {g : ℝ × Space → ℝ} (hg : Continuous g) (hK : IsCompact K)
    (hs : ∀ t x, x ∉ K → g (t, x) = 0) (a b : ℝ) :
    Integrable g ((volume.restrict (uIoc a b)).prod volume) := by
  have e : (volume.restrict (uIoc a b)).prod (volume : Measure Space) =
      (volume.prod volume).restrict (uIoc a b ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [e]
  have h1 : IntegrableOn g (uIcc a b ×ˢ K) (volume.prod volume) :=
    hg.continuousOn.integrableOn_compact (isCompact_uIcc.prod hK)
  have h2 : IntegrableOn g (uIcc a b ×ˢ K) ((volume.prod volume).restrict (uIoc a b ×ˢ univ)) :=
    h1.mono_measure Measure.restrict_le_self
  refine h2.integrable_of_ae_notMem_eq_zero ?_
  filter_upwards [ae_restrict_mem (measurableSet_uIoc.prod MeasurableSet.univ)] with p hp hpK
  apply hs
  intro hx
  exact hpK ⟨uIoc_subset_uIcc hp.1, hx⟩

/-- **Fundamental theorem of calculus on a slab.** `∫ₐᵇ ∫ ∂ₜF = ∫ F(b) − ∫ F(a)`. -/
theorem slab_ftc {F : ℝ → Space → ℝ} (hF : Localized K F) (hK : IsCompact K) (a b : ℝ) :
    ∫ t in a..b, ∫ x, dt F t x = (∫ x, F b x) - ∫ x, F a x := by
  rw [intervalIntegral_integral_swap (f := fun t x => dt F t x)
    (integrable_slab hF.continuous_dt hK (fun t x hx => hF.dt_supp t hx) a b)]
  have h : ∀ x, ∫ t in a..b, dt F t x = F b x - F a x := fun x =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF.hasDerivAt t x)
      ((hF.continuous_dt.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
  simp_rw [h]
  exact integral_sub
    ((hF.slice b).continuous.integrable_of_hasCompactSupport (μ := volume) (hF.compact hK b))
    ((hF.slice a).continuous.integrable_of_hasCompactSupport (μ := volume) (hF.compact hK a))

/-- `∫ ∂ⱼf = 0` for compactly supported `C¹` `f`. -/
theorem integral_pd {f : Space → ℝ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (j : Fin 3) :
    ∫ x, pd f j x = 0 := by
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ : Space => (1 : ℝ)) (g := f) (v := Pi.single j 1)
    (by simp)
    (by
      have := (continuous_pd hf j).integrable_of_hasCompactSupport (μ := volume)
        (hasCompactSupport_pd hc j)
      simp only [one_mul]; exact this)
    (by simpa using hf.continuous.integrable_of_hasCompactSupport (μ := volume) hc)
    (fun x _ => differentiableAt_const _) (fun x _ => (hf.differentiable one_ne_zero) x)
  simpa [pd] using key

/-! ## The virial theorem -/

/-- A tensor field `T^{μν}(t, x)` on time × space; index `0` is time, `k.succ` is space. -/
abbrev Tensor := Fin 4 → Fin 4 → ℝ → Space → ℝ

/-- **Conservation** `∂ₜT^{0ν} + ∂ₖT^{kν} = 0`. -/
def Conserved (T : Tensor) : Prop :=
  ∀ ν t x, dt (T 0 ν) t x + ∑ k : Fin 3, pd (T k.succ ν t) k x = 0

/-- **Traceless** in signature `(+,−,−,−)`: `T^μ_μ = T^{00} − Σₖ T^{kk} = 0`. -/
def Traceless (T : Tensor) : Prop :=
  ∀ t x, T 0 0 t x = ∑ k : Fin 3, T k.succ k.succ t x

theorem Localized.coord_mul {F : ℝ → Space → ℝ} (hF : Localized K F) (i : Fin 3) :
    Localized K (fun t x => x i * F t x) where
  smooth := ContDiff.mul (f := fun p : ℝ × Space => p.2 i)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.comp contDiff_snd)
    hF.smooth
  supp t x hx := by simp [hF.supp t x hx]

theorem Localized.dt_coord_mul {F : ℝ → Space → ℝ} (hF : Localized K F) (i : Fin 3) (t : ℝ)
    (x : Space) : dt (fun t x => x i * F t x) t x = x i * dt F t x :=
  (hF.coord_mul i).dt_eq ((hF.hasDerivAt t x).const_mul (x i))

/-- On each time slice, `∫ xᵢ ∂ₜT^{0j} = ∫ T^{ij}`: conservation, then integration by parts. -/
theorem slice_virial {T : Tensor} (hT : ∀ μ ν, Localized K (T μ ν)) (hK : IsCompact K)
    (hc : Conserved T) (i : Fin 3) (j : Fin 4) (t : ℝ) :
    ∫ x, x i * dt (T 0 j) t x = ∫ x, T i.succ j t x := by
  have h : ∀ x, x i * dt (T 0 j) t x = -∑ k : Fin 3, x i * pd (T k.succ j t) k x := by
    intro x
    have : dt (T 0 j) t x = -∑ k : Fin 3, pd (T k.succ j t) k x := by linarith [hc j t x]
    rw [this, mul_neg, Finset.mul_sum]
  simp_rw [h]
  rw [integral_neg, integral_finsetSum _ (fun k _ => integrable_coord_mul
    (continuous_pd ((hT _ _).slice t) k) (hasCompactSupport_pd ((hT _ _).compact hK t) k) i)]
  simp only [integral_coord_mul_pd ((hT _ _).slice t) ((hT _ _).compact hK t)]
  simp

/-- **The virial theorem.** For a conserved, localized tensor whose momentum density `T^{0j}`
returns to its initial value after a time `P` (for instance a periodic one), every stress
averages to zero over that time: `∫₀ᴾ ∫ T^{ij} = 0`. -/
theorem laue_virial {T : Tensor} (hT : ∀ μ ν, Localized K (T μ ν)) (hK : IsCompact K)
    (hc : Conserved T) {P : ℝ} {j : Fin 4} (hper : ∀ x, T 0 j P x = T 0 j 0 x) (i : Fin 3) :
    ∫ t in (0 : ℝ)..P, ∫ x, T i.succ j t x = 0 := by
  have h := slab_ftc ((hT 0 j).coord_mul i) hK 0 P
  simp only [(hT 0 j).dt_coord_mul i, slice_virial hT hK hc i j] at h
  rw [h]
  simp [hper]

/-- **Energy is conserved**: `∫ T^{00}` is the same at every time. -/
theorem energy_const {T : Tensor} (hT : ∀ μ ν, Localized K (T μ ν)) (hK : IsCompact K)
    (hc : Conserved T) (t : ℝ) : ∫ x, T 0 0 t x = ∫ x, T 0 0 0 x := by
  have h := slab_ftc (hT 0 0) hK 0 t
  have h0 : ∀ s, ∫ x, dt (T 0 0) s x = 0 := by
    intro s
    have : ∀ x, dt (T 0 0) s x = -∑ k : Fin 3, pd (T k.succ 0 s) k x := fun x => by
      linarith [hc 0 s x]
    simp_rw [this]
    rw [integral_neg, integral_finsetSum _ (fun k _ =>
      (continuous_pd ((hT _ _).slice s) k).integrable_of_hasCompactSupport
        (hasCompactSupport_pd ((hT _ _).compact hK s) k))]
    simp [integral_pd ((hT _ _).slice s) ((hT _ _).compact hK s)]
  simp only [h0, intervalIntegral.integral_zero] at h
  linarith

/-- **Laue's theorem.** A conserved, traceless tensor with non-negative energy density, localized
in a fixed compact set and with its momentum density back to its initial value after a time
`P > 0`, has zero energy density everywhere, at every time. -/
theorem laue {T : Tensor} (hT : ∀ μ ν, Localized K (T μ ν)) (hK : IsCompact K)
    (hc : Conserved T) (htr : Traceless T) (hpos : ∀ t x, 0 ≤ T 0 0 t x) {P : ℝ} (hP : 0 < P)
    (hper : ∀ (k : Fin 3) x, T 0 k.succ P x = T 0 k.succ 0 x) (t : ℝ) (x : Space) :
    T 0 0 t x = 0 := by
  have hint : ∀ μ ν s, Integrable (T μ ν s) :=
    fun μ ν s =>
      ((hT μ ν).slice s).continuous.integrable_of_hasCompactSupport ((hT μ ν).compact hK s)
  have hsum : ∀ s, ∫ y, T 0 0 s y = ∑ k : Fin 3, ∫ y, T k.succ k.succ s y := fun s => by
    rw [← integral_finsetSum _ (fun k _ => hint _ _ s)]
    exact congrArg _ (funext fun y => htr s y)
  have hii : ∀ k : Fin 3, IntervalIntegrable (fun s => ∫ y, T k.succ k.succ s y) volume 0 P := by
    intro k
    rw [intervalIntegrable_iff]
    exact (integrable_slab (hT _ _).continuous hK (fun s y hy => (hT _ _).supp s y hy) 0 P)
      |>.integral_prod_left
  have hE : ∫ s in (0 : ℝ)..P, ∫ y, T 0 0 s y = 0 := by
    simp_rw [hsum]
    rw [intervalIntegral.integral_finsetSum (fun k _ => hii k)]
    exact Finset.sum_eq_zero fun k _ => laue_virial hT hK hc (hper k) k
  simp only [energy_const hT hK hc, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    at hE
  have h0 : ∫ y, T 0 0 t y = 0 := by
    rw [energy_const hT hK hc t]
    exact (mul_eq_zero.mp hE).resolve_left hP.ne'
  by_contra hx
  have := ((hT 0 0).slice t).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (μ := volume) ((hT 0 0).compact hK t) (fun y => hpos t y) hx
  linarith

/-! ## Maxwell's tensor -/

/-- A spatial partial derivative of a slice is the derivative on time × space in the direction
`(0, eₖ)`. -/
theorem pd_slice_eq {G : ℝ × Space → ℝ} (hG : Differentiable ℝ G) (t : ℝ) (x : Space)
    (k : Fin 3) : pd (fun y => G (t, y)) k x = fderiv ℝ G (t, x) (0, Pi.single k 1) := by
  have h := (hG (t, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  change fderiv ℝ (G ∘ Prod.mk t) x (Pi.single k 1) = _
  rw [h.fderiv]
  rfl

/-- **Maxwell's equations in vacuum** (no charges or currents, `c = 1`), for fields `E`, `B` on
time × space: `∂ₜE = ∇×B`, `∂ₜB = −∇×E`, `∇·E = 0`, `∇·B = 0`. The derivatives are `fderiv`s,
which are `0` where a field is not differentiable, so the predicate alone is also satisfied by
some non-differentiable fields. Every theorem that uses it (`maxwell_laue`, `maxwellT_conserved`)
assumes `C¹` fields separately. -/
structure Maxwell (E B : ℝ → Space → Space) : Prop where
  ampere : ∀ t x i, dt (fun t x => E t x i) t x = curl3 (B t) x i
  faraday : ∀ t x i, dt (fun t x => B t x i) t x = -curl3 (E t) x i
  gaussE : ∀ t x, ∑ k : Fin 3, pd (fun y => E t y k) k x = 0
  gaussB : ∀ t x, ∑ k : Fin 3, pd (fun y => B t y k) k x = 0

/-- The energy density `½(E² + B²)`. -/
def emEnergy (e b : Space) : ℝ :=
  (e 0 * e 0 + e 1 * e 1 + e 2 * e 2 + b 0 * b 0 + b 1 * b 1 + b 2 * b 2) / 2

/-- **Maxwell's energy-momentum tensor** `T^{μν}`: energy density `½(E² + B²)`, momentum density
(Poynting vector) `E × B`, and stress `T^{ij} = −EᵢEⱼ − BᵢBⱼ + ½δᵢⱼ(E² + B²)`. -/
def maxwellT (E B : ℝ → Space → Space) : Tensor := fun μ ν t x =>
  let e := E t x
  let b := B t x
  let u := emEnergy e b
  (![![u, e 1 * b 2 - e 2 * b 1, e 2 * b 0 - e 0 * b 2, e 0 * b 1 - e 1 * b 0],
     ![e 1 * b 2 - e 2 * b 1, u - e 0 * e 0 - b 0 * b 0, -(e 0 * e 1) - b 0 * b 1,
       -(e 0 * e 2) - b 0 * b 2],
     ![e 2 * b 0 - e 0 * b 2, -(e 1 * e 0) - b 1 * b 0, u - e 1 * e 1 - b 1 * b 1,
       -(e 1 * e 2) - b 1 * b 2],
     ![e 0 * b 1 - e 1 * b 0, -(e 2 * e 0) - b 2 * b 0, -(e 2 * e 1) - b 2 * b 1,
       u - e 2 * e 2 - b 2 * b 2]] : Fin 4 → Fin 4 → ℝ) μ ν

/-- Maxwell's tensor is traceless: `T^{00} = Σₖ T^{kk}`. -/
theorem maxwellT_traceless (E B : ℝ → Space → Space) : Traceless (maxwellT E B) := by
  intro t x
  simp [maxwellT, Fin.sum_univ_three, emEnergy]
  ring

/-- Its energy density is non-negative. -/
theorem maxwellT_energy_nonneg (E B : ℝ → Space → Space) (t : ℝ) (x : Space) :
    0 ≤ maxwellT E B 0 0 t x := by
  simp only [maxwellT, emEnergy]
  simp only [Matrix.cons_val_zero]
  have := mul_self_nonneg (E t x 0); have := mul_self_nonneg (E t x 1)
  have := mul_self_nonneg (E t x 2); have := mul_self_nonneg (B t x 0)
  have := mul_self_nonneg (B t x 1); have := mul_self_nonneg (B t x 2)
  linarith

/-- Zero energy density means zero field. -/
theorem maxwellT_energy_eq_zero {E B : ℝ → Space → Space} {t : ℝ} {x : Space}
    (h : maxwellT E B 0 0 t x = 0) : E t x = 0 ∧ B t x = 0 := by
  simp [maxwellT, emEnergy] at h
  have h0 := mul_self_nonneg (E t x 0); have h1 := mul_self_nonneg (E t x 1)
  have h2 := mul_self_nonneg (E t x 2); have h3 := mul_self_nonneg (B t x 0)
  have h4 := mul_self_nonneg (B t x 1); have h5 := mul_self_nonneg (B t x 2)
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩ <;> fin_cases i <;>
    simp <;> nlinarith

variable {E B : ℝ → Space → Space}

/-- Maxwell's tensor of `C¹` fields vanishing outside `K` is localized in `K`. -/
theorem maxwellT_localized (hE : ∀ i, ContDiff ℝ 1 fun p : ℝ × Space => E p.1 p.2 i)
    (hB : ∀ i, ContDiff ℝ 1 fun p : ℝ × Space => B p.1 p.2 i)
    (hs : ∀ t x, x ∉ K → E t x = 0 ∧ B t x = 0) (μ ν : Fin 4) :
    Localized K (maxwellT E B μ ν) where
  smooth := by
    have e0 := hE 0; have e1 := hE 1; have e2 := hE 2
    have b0 := hB 0; have b1 := hB 1; have b2 := hB 2
    fin_cases μ <;> fin_cases ν <;> simp only [maxwellT, emEnergy, Fin.isValue, Fin.zero_eta,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Fin.mk_one,
        Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val] <;> fun_prop
  supp t x hx := by
    obtain ⟨h1, h2⟩ := hs t x hx
    fin_cases μ <;> fin_cases ν <;> simp [maxwellT, emEnergy, h1, h2]

/-- **Maxwell's equations conserve Maxwell's tensor**: Poynting's theorem and momentum
conservation, `∂ₜT^{0ν} + ∂ₖT^{kν} = 0`. -/
theorem maxwellT_conserved (hE : ∀ i, ContDiff ℝ 1 fun p : ℝ × Space => E p.1 p.2 i)
    (hB : ∀ i, ContDiff ℝ 1 fun p : ℝ × Space => B p.1 p.2 i) (hM : Maxwell E B) :
    Conserved (maxwellT E B) := by
  intro ν t x
  have dE : ∀ a, Differentiable ℝ fun p : ℝ × Space => E p.1 p.2 a :=
    fun a => (hE a).differentiable one_ne_zero
  have dB : ∀ a, Differentiable ℝ fun p : ℝ × Space => B p.1 p.2 a :=
    fun a => (hB a).differentiable one_ne_zero
  have e0 := dE 0; have e1 := dE 1; have e2 := dE 2
  have b0 := dB 0; have b1 := dB 1; have b2 := dB 2
  have pE : ∀ a k, pd (fun y => E t y a) k x =
      fderiv ℝ (fun p : ℝ × Space => E p.1 p.2 a) (t, x) (0, Pi.single k 1) :=
    fun a k => pd_slice_eq (dE a) t x k
  have pB : ∀ a k, pd (fun y => B t y a) k x =
      fderiv ℝ (fun p : ℝ × Space => B p.1 p.2 a) (t, x) (0, Pi.single k 1) :=
    fun a k => pd_slice_eq (dB a) t x k
  have pT : ∀ μ ν k, pd (maxwellT E B μ ν t) k x =
      fderiv ℝ (fun p : ℝ × Space => maxwellT E B μ ν p.1 p.2) (t, x) (0, Pi.single k 1) :=
    fun μ ν k => pd_slice_eq (((maxwellT_localized (K := univ) hE hB
      (fun t x hx => absurd (mem_univ x) hx) μ ν).smooth).differentiable one_ne_zero) t x k
  have am := hM.ampere t x
  have fa := hM.faraday t x
  have gE := hM.gaussE t x
  have gB := hM.gaussB t x
  simp only [curl3, pE, pB, Fin.sum_univ_three] at am fa gE gB
  have am0 := am 0; have am1 := am 1; have am2 := am 2
  have fa0 := fa 0; have fa1 := fa 1; have fa2 := fa 2
  simp only [dt] at am0 am1 am2 fa0 fa1 fa2
  simp only [dt, pT, Fin.sum_univ_three]
  simp at am0 am1 am2 fa0 fa1 fa2
  fin_cases ν <;> simp [maxwellT, emEnergy] <;>
    simp (disch := fun_prop) only [div_eq_mul_inv, fderiv_mul_const, fderiv_fun_add,
      fderiv_fun_sub, fderiv_fun_mul, fderiv_fun_neg, add_apply, sub_apply, neg_apply,
      smul_apply, smul_eq_mul]
  · linear_combination E t x 0 * am0 + E t x 1 * am1 + E t x 2 * am2 + B t x 0 * fa0 +
      B t x 1 * fa1 + B t x 2 * fa2
  · linear_combination B t x 2 * am1 + E t x 1 * fa2 - B t x 1 * am2 - E t x 2 * fa1 -
      E t x 0 * gE - B t x 0 * gB
  · linear_combination B t x 0 * am2 + E t x 2 * fa0 - B t x 2 * am0 - E t x 0 * fa2 -
      E t x 1 * gE - B t x 1 * gB
  · linear_combination B t x 1 * am0 + E t x 0 * fa1 - B t x 0 * am1 - E t x 1 * fa0 -
      E t x 2 * gE - B t x 2 * gB

/-- **No localized, periodic, source-free electromagnetic field.** A `C¹` solution of Maxwell's
vacuum equations that vanishes outside a fixed compact set at every time, and returns to its
initial state after a time `P > 0`, is zero everywhere, at every time. A self-sustaining
electromagnetic structure therefore needs stresses that are not electromagnetic. -/
theorem maxwell_laue (hK : IsCompact K) (hE : ∀ i, ContDiff ℝ 1 fun p : ℝ × Space => E p.1 p.2 i)
    (hB : ∀ i, ContDiff ℝ 1 fun p : ℝ × Space => B p.1 p.2 i)
    (hs : ∀ t x, x ∉ K → E t x = 0 ∧ B t x = 0) (hM : Maxwell E B) {P : ℝ} (hP : 0 < P)
    (hper : ∀ x, E P x = E 0 x ∧ B P x = B 0 x) (t : ℝ) (x : Space) :
    E t x = 0 ∧ B t x = 0 :=
  maxwellT_energy_eq_zero <| laue (maxwellT_localized hE hB hs) hK (maxwellT_conserved hE hB hM)
    (maxwellT_traceless E B) (maxwellT_energy_nonneg E B) hP
    (fun k y => by
      obtain ⟨h1, h2⟩ := hper y
      fin_cases k <;> simp [maxwellT, h1, h2]) t x

/-! ## The hypotheses are needed -/

/-- `Maxwell` is not vacuous: a uniform electric field solves it (`maxwell_not_ramp` shows that
the ramp `E = (t, 0, 0)` with `B = 0` does not). -/
theorem maxwell_uniform : Maxwell (fun _ _ => Pi.single 0 1) (fun _ _ => 0) where
  ampere t x i := by fin_cases i <;> simp [dt, curl3, pd]
  faraday t x i := by fin_cases i <;> simp [dt, curl3, pd]
  gaussE t x := by simp [pd]
  gaussB t x := by simp [pd]

/-- The ramp `E = (t, 0, 0)` with `B = 0` does not solve `Maxwell`: `Maxwell` fails somewhere. -/
theorem maxwell_not_ramp : ¬ Maxwell (fun t _ => Pi.single 0 t) (fun _ _ => 0) := by
  intro h
  have := h.ampere 0 0 0
  have hd : HasDerivAt (fun s : ℝ => (Pi.single 0 s : Space) 0) 1 0 := by
    simpa using hasDerivAt_id' (0 : ℝ)
  have hl : Localized univ (fun t (_ : Space) => (Pi.single 0 t : Space) 0) :=
    ⟨by simpa using contDiff_fst, fun t x hx => absurd (mem_univ x) hx⟩
  rw [hl.dt_eq hd] at this
  simp [curl3, pd] at this

/-- The uniform field of `maxwell_uniform` has energy density `½` at every point. -/
theorem maxwell_uniform_energy (t : ℝ) (x : Space) :
    maxwellT (fun _ _ => Pi.single 0 1) (fun _ _ => 0) 0 0 t x = 1 / 2 := by
  simp [maxwellT, emEnergy]

/-- `Conserved` is not vacuous: an energy density growing in time with no flux, `T^{00} = t`,
is not conserved. -/
theorem not_conserved_growing :
    ¬ Conserved (fun μ ν t _ => if μ = 0 ∧ ν = 0 then t else 0) := by
  intro h
  have := h 0 0 0
  have hl :
      Localized univ (fun t (_ : Space) => if (0 : Fin 4) = 0 ∧ (0 : Fin 4) = 0 then t else 0) :=
    ⟨by simpa using contDiff_fst, fun t x hx => absurd (mem_univ x) hx⟩
  rw [hl.dt_eq (by simpa using hasDerivAt_id' (0 : ℝ))] at this
  simp [Fin.succ_ne_zero, pd] at this

/-- No compact set localizes a nonzero constant. -/
theorem not_localized_const (hK : IsCompact K) {c : ℝ} (hc : c ≠ 0) :
    ¬ Localized K (fun _ _ => c) := by
  intro h
  obtain ⟨x, hx⟩ := (Set.ne_univ_iff_exists_notMem K).mp hK.ne_univ
  exact hc (h.supp 0 x hx)

/-- **Compact support is needed.** The uniform field solves Maxwell's equations (`maxwell_uniform`),
is periodic for every `P` (it is constant in time), and its energy density `½` is not localized in
any compact set. -/
theorem maxwell_uniform_not_localized (hK : IsCompact K) :
    ¬ Localized K (maxwellT (fun _ _ => Pi.single 0 1) (fun _ _ => 0) 0 0) :=
  fun h => not_localized_const hK (c := 1 / 2) (by norm_num)
    (by convert h using 1; exact (funext₂ maxwell_uniform_energy).symm)

/-- **Tracelessness is needed: a static lump of matter.** The tensor with energy density a smooth
bump `f ≥ 0` and every other component zero (dust at rest) is localized, conserved, unchanged in
time and has positive energy. Laue's theorem does not apply because its trace `T^μ_μ = f` is not
zero: matter stresses, unlike Maxwell's, can hold a localized energy. -/
theorem laue_needs_traceless : ∃ (T : Tensor) (K : Set Space), IsCompact K ∧
    (∀ μ ν, Localized K (T μ ν)) ∧ Conserved T ∧ (∀ t x, 0 ≤ T 0 0 t x) ∧
    (∀ (k : Fin 3) x, T 0 k.succ 1 x = T 0 k.succ 0 x) ∧ 0 < ∫ x, T 0 0 0 x ∧
    ¬ Traceless T := by
  let f : ContDiffBump (0 : Space) := ⟨1, 2, one_pos, one_lt_two⟩
  let T : Tensor := fun μ ν _ x => if μ = 0 ∧ ν = 0 then f x else 0
  have hloc : ∀ μ ν, Localized (tsupport f) (T μ ν) := fun μ ν => by
    by_cases h : μ = 0 ∧ ν = 0
    · simp only [T, h, and_self, ite_true]
      exact ⟨f.contDiff.comp contDiff_snd, fun t x hx => image_eq_zero_of_notMem_tsupport hx⟩
    · simp only [T, h, ite_false]
      exact ⟨contDiff_const, fun _ _ _ => rfl⟩
  refine ⟨T, tsupport f, f.hasCompactSupport, hloc, ?_, ?_, ?_, ?_, ?_⟩
  · intro ν t x
    have h0 : dt (T 0 ν) t x = 0 := (hloc 0 ν).dt_eq (hasDerivAt_const t _)
    have hk : ∀ k : Fin 3, pd (T k.succ ν t) k x = 0 := fun k => by
      have : T k.succ ν t = fun _ => 0 := funext fun y => by simp [T, Fin.succ_ne_zero]
      rw [this]; simp [pd]
    simp [h0, hk]
  · intro t x; simp only [T, and_self, ite_true]; exact f.nonneg
  · intro k x; simp [T, Fin.succ_ne_zero]
  · simpa [T] using f.integral_pos
  · intro h
    have := h 0 0
    simp only [T, and_self, ite_true, Fin.succ_ne_zero, ite_false,
      Finset.sum_const_zero] at this
    exact (f.one_of_mem_closedBall (by simp [f])).symm.trans this |> one_ne_zero

end Zitter
