/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.PlanarSeries

/-!
# Six scalar derivatives of a stationary sheet

Assume a=b=r in the central plane, so the current is at rest.
The initial field is zero, but neither of the two potentials is
specified. Put d=h-k, v=h+k-2m and E=m²-hk at the center.
Derivatives are raw spatial derivatives, not Taylor coefficients.
-/
noncomputable section
namespace Zitter.SelfField
open Set Filter Topology Real

private abbrev State := Fin 6 → ℝ
variable {m q : ℝ} {u : ℝ → State} {r h k : ℝ}

private theorem mul0 (a b : ℕ → ℝ) : leibnizPair a b 0 =
    a 0 * b 0 := by
  norm_num [leibnizPair,Finset.sum_range_succ,Nat.choose]

private theorem mul1 (a b : ℕ → ℝ) : leibnizPair a b 1 =
    a 0 * b 1 + a 1 * b 0 := by
  norm_num [leibnizPair,Finset.sum_range_succ,Nat.choose]

private theorem mul2 (a b : ℕ → ℝ) : leibnizPair a b 2 =
    a 0 * b 2 + 2 * a 1 * b 1 + a 2 * b 0 := by
  norm_num [leibnizPair,Finset.sum_range_succ,Nat.choose]

private theorem mul3 (a b : ℕ → ℝ) : leibnizPair a b 3 =
    a 0 * b 3 + 3 * a 1 * b 2 + 3 * a 2 * b 1 + a 3 * b 0 := by
  norm_num [leibnizPair,Finset.sum_range_succ,Nat.choose]

private theorem mul4 (a b : ℕ → ℝ) : leibnizPair a b 4 =
    a 0 * b 4 + 4 * a 1 * b 3 + 6 * a 2 * b 2 + 4 * a 3 * b 1 +
    a 4 * b 0 := by
  norm_num [leibnizPair,Finset.sum_range_succ,Nat.choose]

private theorem mul5 (a b : ℕ → ℝ) : leibnizPair a b 5 =
    a 0 * b 5 + 5 * a 1 * b 4 + 10 * a 2 * b 3 + 10 * a 3 * b 2 +
    5 * a 4 * b 1 + a 5 * b 0 := by
  norm_num [leibnizPair,Finset.sum_range_succ,Nat.choose]

private theorem mul6 (a b : ℕ → ℝ) : leibnizPair a b 6 =
    a 0 * b 6 + 6 * a 1 * b 5 + 15 * a 2 * b 4 + 20 * a 3 * b 3 +
    15 * a 4 * b 2 + 6 * a 5 * b 1 + a 6 * b 0 := by
  norm_num [leibnizPair,Finset.sum_range_succ,Nat.choose]

set_option maxHeartbeats 6000000 in
-- Expand the product rule through sixth order for the four coupled profiles.
/-- Exact scalar derivatives. The fourth and fifth identities subtract
a term already determined by lower derivatives. No division is needed
and the identities include zero mass, amplitude or charge. -/
theorem sheet_derivatives (e : u 0 = ![r, r, h, k, 0, 0])
    (sys : ∀ y, HasDerivAt u (planarSystem m q (u y)) y) :
    let N := sheetDensity u
    let d := h-k
    let v := h+k-2*m
    let E := m^2-h*k
    let Q := q^2*r^2
    N 0 = r^2 ∧ N 1 = r^2*d ∧ N 2 = r^2*(d^2-2*m*v) ∧ N 3 = 4*E*N 1 ∧
    N 4 - 4*E*N 2 = 2*r^2*Q*(v-2*m) ∧ N 5 - 4*E*N 3 = 4*r^2*d*Q*(v-5*m) ∧
    N 6 - 4*E*N 4 = 2*r^2*Q*(-30*d^2*m+7*d^2*v+40*m^2*v-4*m*v^2+2*Q-10*v^3) := by
  let Z := fun (i : Fin 6) (n : ℕ) => iteratedDeriv n (fun x => u x i) 0
  let A := Z 0
  let B := Z 1
  let H := Z 2
  let K := Z 3
  obtain ⟨z,p,l,da,db,dh,dk,dN⟩ := planar_recurrence sys
  have z₁ : A 0 = r := (z 0).trans (congrFun e 0)
  have z₂ : B 0 = r := (z 1).trans (congrFun e 1)
  have z₃ : H 0 = h := (z 2).trans (congrFun e 2)
  have z₄ : K 0 = k := (z 3).trans (congrFun e 3)
  have z₅ : H 1 = 0 := p.trans (congrFun e 4)
  have z₆ : K 1 = 0 := l.trans (congrFun e 5)
  change ∀ n, sheetDensity u n = (leibnizPair A A n + leibnizPair B B n) / 2 at dN
  dsimp only
  have aOne : A 1 = m * A 0 - leibnizPair K B 0 := da 0
  have bOne : B 1 = leibnizPair H A 0 - m * B 0 := db 0
  have h2 : H 2 = q^2 * leibnizPair B B 0 := dh 0
  have k2 : K 2 = q^2 * leibnizPair A A 0 := dk 0
  have a2 : A 2 = m * A 1 - leibnizPair K B 1 := da 1
  have b2 : B 2 = leibnizPair H A 1 - m * B 1 := db 1
  have h3 : H 3 = q^2 * leibnizPair B B 1 := dh 1
  have k3 : K 3 = q^2 * leibnizPair A A 1 := dk 1
  have a3 : A 3 = m * A 2 - leibnizPair K B 2 := da 2
  have b3 : B 3 = leibnizPair H A 2 - m * B 2 := db 2
  have h4 : H 4 = q^2 * leibnizPair B B 2 := dh 2
  have k4 : K 4 = q^2 * leibnizPair A A 2 := dk 2
  have a4 : A 4 = m * A 3 - leibnizPair K B 3 := da 3
  have b4 : B 4 = leibnizPair H A 3 - m * B 3 := db 3
  have h5 : H 5 = q^2 * leibnizPair B B 3 := dh 3
  have k5 : K 5 = q^2 * leibnizPair A A 3 := dk 3
  have a5 : A 5 = m * A 4 - leibnizPair K B 4 := da 4
  have b5 : B 5 = leibnizPair H A 4 - m * B 4 := db 4
  have a6 : A 6 = m * A 5 - leibnizPair K B 5 := da 5
  have b6 : B 6 = leibnizPair H A 5 - m * B 5 := db 5
  simp only [dN, aOne,bOne,h2,k2,a2,b2,h3,k3,a3,b3,h4,
    k4,a4,b4,h5,k5,a5,b5,a6,b6, z₁,z₂,z₃,z₄,z₅,z₆,
    mul0,mul1,mul2,mul3,mul4,mul5,mul6]
  exact ⟨by ring,by ring,by ring,by ring,by ring,by ring,by ring⟩

end Zitter.SelfField
