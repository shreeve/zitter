/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.DressedLepton

/-!
# The nested two-loop magnetic moment from the two unreduced loops

The inner Euclidean tensor is charge-subtracted and its regulator
removed first. Insert its analytic photon line in the original
real-energy vertex. No spectral insertion rule or magnetic kernel
is an input to IsShift. The order of the limits is explicit.
-/

noncomputable section
namespace Zitter.Dressed
open Real Set Filter Topology ElectronLoop Vertex

variable {m M α : ℝ} {C : Fin 4 → SpinMatrix 4} {P : ℂ → ℂ}

/-- For any continuation and any on-shell spacelike approach, remove
the causal regulator after integration and then remove the heavy
translated line jointly with taking the external momentum soft. -/
theorem nested {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {p k : ι → Spacetime} {A : ι → ℝ}
    (hm : 0 < m) (hM : 0 < M) (outer : OnShellModes C m) (loop : OnShellModes C M)
    (hα : 0 ≤ α) (g : Continues (inner (gammaOf C) M α) P)
    (legs : ∀ᶠ i in l, Q (p i) = m ^ 2 ∧ Q (k i) = m ^ 2 ∧ Q (k i - p i) < 0)
    (soft : Tendsto (fun i => Q (k i - p i)) l (𝓝 0)) (uv : Tendsto A l atTop) :
    Tendsto (fun i => value P (A i) (gammaOf C) m α (p i) (k i)) l
      (𝓝 ((α/π)^2 * lepton ((m/M)^2))) := by
  apply (Causal.causal_lepton hm hM outer loop hα legs soft uv).congr'
  filter_upwards [legs, uv.eventually (eventually_ge_atTop 0)] with i e hi
  exact (from_bubble hm hM ((onShellModes_iff hm.ne').mp outer)
    ((onShellModes_iff hM.ne').mp loop) hα hi e.1 e.2.1 e.2.2 g).limUnder_eq.symm

/-- A possible answer from the nested QED prescription in the Breit frame.
Both intermediate limits must exist. No choice of a default value for
a nonexistent causal limit is allowed. -/
def IsShift (m M α : ℝ) (A : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ (P : ℂ → ℂ) (F : ℝ → ℝ), Continues (inner γhatUp M α) P ∧
    (∀ᶠ b in 𝓝[>] (0 : ℝ), Tendsto
      (fun ε => diagram P (A b*m^2) γhatUp m α ε (breit m (-b)) (breit m b))
      (𝓝[>] 0) (𝓝 (F b))) ∧ Tendsto F (𝓝[>] 0) (𝓝 a)

private theorem frame {A : ℝ → ℝ} (uv : Tendsto A (𝓝[>] 0) atTop)
    (hm : 0 < m) (hM : 0 < M) (hα : 0 ≤ α) (g : Continues (inner γhatUp M α) P) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), Tendsto
      (fun ε => diagram P (A b*m^2) γhatUp m α ε (breit m (-b)) (breit m b))
      (𝓝[>] 0) (𝓝 (Causal.leptonVertex γhatUp m M α (A b) (breit m (-b)) (breit m b))) := by
  filter_upwards [self_mem_nhdsWithin, uv.eventually (eventually_ge_atTop 0)] with b hb h
  have ht : Q (breit m b - breit m (-b)) < 0 := by
    rw [breit_transfer]
    exact mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos (show 0 < b from hb))
  have a := from_bubble hm hM (standard_relativistic m) (standard_relativistic M)
    hα h (breit_shell _ _) (breit_shell _ _) ht (P := P)
  rw [gammaOf_standard] at a
  exact a g

/-- The full prescription has exactly one answer for every positive
internal and external mass. -/
theorem shift_iff (hm : 0 < m) (hM : 0 < M) (hα : 0 ≤ α) {A : ℝ → ℝ}
    (uv : Tendsto A (𝓝[>] 0) atTop) (a : ℝ) :
    IsShift m M α A a ↔ a = (α/π)^2 * lepton ((m/M)^2) := by
  rw [← Causal.causal_lepton_iff hm hM hα uv]
  constructor
  · rintro ⟨P,F,g,innerLimit,lim⟩
    apply lim.congr'
    filter_upwards [innerLimit, frame uv hm hM hα g] with b l r
    exact tendsto_nhds_unique l r
  intro lim
  have g := photon_continues (standard_relativistic M) hM α
  rw [gammaOf_standard] at g
  exact ⟨_,_,g,frame uv hm hM hα g,lim⟩

theorem electron_shift (hm : 0 < m) (hα : 0 ≤ α) {A : ℝ → ℝ}
    (uv : Tendsto A (𝓝[>] 0) atTop) (a : ℝ) :
    IsShift m m α A a ↔ a = (α/π)^2 * (119/36 - π^2/3) := by
  rw [shift_iff hm hm hα uv, div_self hm.ne', one_pow, equal_mass]

theorem zero_excluded (hm : 0 < m) (hα : 0 < α) {A : ℝ → ℝ}
    (uv : Tendsto A (𝓝[>] 0) atTop) : ¬ IsShift m m α A 0 := by
  rw [electron_shift hm hα.le uv]
  exact ne_of_lt (mul_pos (by positivity)
    (by linarith [coefficient_range.1] : 0 < 119/36 - π^2/3))

/-- The benchmark interval now starts with the uncombined real-energy
vertex and the analytic continuation of the subtracted Euclidean tensor. -/
theorem muon_shift {R : ℝ} (hm : 0 < m) (hM : 0 < M)
    (h : m / M ∈ Icc (0.00483633159 : ℝ) 0.00483633181)
    (hr : R ∈ Icc (137.035999195 : ℝ) 137.035999217) :
    ∃ a : ℝ, 10 ^ 12 * a ∈ Icc 2.80424483 2.80424511 ∧
      ∀ A : ℝ → ℝ, Tendsto A (𝓝[>] 0) atTop → ∀ v, IsShift m M (1/R) A v ↔ v = a := by
  obtain ⟨a,ha,j⟩ := Causal.causal_muon hm hM h hr
  have hα : 0 ≤ 1/R := one_div_nonneg.mpr (by linarith [hr.1])
  refine ⟨a,ha,fun A uv v => ?_⟩
  rw [shift_iff hm hM hα uv, ← j A uv v, Causal.causal_lepton_iff hm hM hα uv]

end Zitter.Dressed
