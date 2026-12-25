/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCertTable

/-!
# Certified critical lengths through the fifth principal shell
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

variable {σ δ w X : ℝ} {n m l : ℕ}


open Cert

/-- Each line specifies j = l + 1/2, the opposite-parity flag,
the number of upper nodes and two endpoints in millionths. -/
structure Line where
  l : ℕ
  flip : Bool
  nodes : ℕ
  lo : ℕ
  hi : ℕ
deriving DecidableEq

def Line.delta (r : Line) (z : ℝ) :=
  scaledLength z (-signedMass r.flip (r.l + 1)) r.nodes

def Line.valid (r : Line) (z : ℝ) : Prop :=
  r.delta z ∈ Ico ((r.lo : ℝ) / 1000000) ((r.hi : ℝ) / 1000000)

def ironTable : List Line :=
  [⟨0, false, 0, 835740, 835743⟩,
   ⟨0, false, 1, 3195833, 3195836⟩,
   ⟨0, true, 0, 4506577, 4506580⟩,
   ⟨1, false, 0, 4535342, 4535345⟩,
   ⟨0, false, 2, 7115708, 7115711⟩,
   ⟨0, true, 1, 8810535, 8810538⟩,
   ⟨1, false, 1, 8854952, 8854955⟩,
   ⟨1, true, 0, 10927442, 10927445⟩,
   ⟨2, false, 0, 10941473, 10941476⟩,
   ⟨0, false, 3, 12602380, 12602383⟩,
   ⟨0, true, 2, 14641212, 14641215⟩,
   ⟨1, false, 2, 14700434, 14700437⟩,
   ⟨1, true, 1, 17176937, 17176940⟩,
   ⟨2, false, 1, 17196398, 17196401⟩,
   ⟨2, true, 0, 20052351, 20052353⟩,
   ⟨3, false, 0, 20061587, 20061590⟩,
   ⟨0, false, 4, 19657631, 19657634⟩,
   ⟨0, true, 3, 22013147, 22013150⟩,
   ⟨1, false, 3, 22086899, 22086902⟩,
   ⟨1, true, 2, 24938037, 24938040⟩,
   ⟨2, false, 2, 24962581, 24962584⟩,
   ⟨2, true, 1, 28232997, 28233000⟩,
   ⟨3, false, 1, 28245026, 28245029⟩,
   ⟨3, true, 0, 31891332, 31891335⟩,
   ⟨4, false, 0, 31898203, 31898206⟩]

theorem iron_coverage :
    ironTable.map (fun r => (r.l,r.flip,r.nodes)) =
      (List.range 5).flatMap (fun m => (List.range (2 * m + 1)).map
        (fun i => (i / 2,decide (i % 2 = 1),m - (i + 1) / 2))) := by decide +kernel

theorem iron_width :
    ∀ r ∈ ironTable, 0 < r.lo ∧ r.lo < r.hi ∧ r.hi ≤ r.lo + 3 := by decide +kernel

theorem iron_catalogue (h : Iron z) :
    ∀ r ∈ ironTable, r.valid z := by
  simp only [ironTable,List.forall_mem_cons,List.not_mem_nil,false_implies]
  unfold Line.valid Line.delta scaledLength
  norm_num [signedMass,mem_Ico]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have a := And.intro (oneSLower_bound h) (oneSUpper_bound h)
    norm_num at a
    exact a
  · have a := And.intro (twoSLower_bound h) (twoSUpper_bound h)
    norm_num at a
    exact a
  · have a := And.intro (twoPLower_bound h) (twoPUpper_bound h)
    norm_num at a
    exact a
  · have a := And.intro (twoPHigherLower_bound h) (twoPHigherUpper_bound h)
    norm_num at a
    exact a
  · have a := And.intro (threeSLower_bound h) (threeSUpper_bound h)
    norm_num at a
    exact a
  · have a := And.intro (threePLower_bound h) (threePUpper_bound h)
    norm_num at a
    exact a
  · have a := And.intro (threePHigherLower_bound h) (threePHigherUpper_bound h)
    norm_num at a
    exact a
  · have a := And.intro (threeDLower_bound h) (threeDUpper_bound h)
    norm_num at a
    exact a
  · have a := And.intro (threeDHigherLower_bound h) (threeDHigherUpper_bound h)
    norm_num at a
    exact a
  · have a := And.intro (fourSLower_bound h) (fourSUpper_bound h)
    norm_num at a
    exact a
  · have a := And.intro (fourPLower_bound h) (fourPUpper_bound h)
    norm_num at a
    exact a
  · have a := And.intro (fourPHigherLower_bound h) (fourPHigherUpper_bound h)
    norm_num at a
    exact a
  · have a := And.intro (fourDLower_bound h) (fourDUpper_bound h)
    norm_num at a
    exact a
  · have a := And.intro (fourDHigherLower_bound h) (fourDHigherUpper_bound h)
    norm_num at a
    exact a
  · have a := And.intro (fourFLower_bound h) (fourFUpper_bound h)
    norm_num at a
    exact a
  · have a := And.intro (fourFHigherLower_bound h) (fourFHigherUpper_bound h)
    norm_num at a
    exact a
  · have a := And.intro (fiveSLower_bound h) (fiveSUpper_bound h)
    norm_num at a
    exact a
  · have a := And.intro (fivePLower_bound h) (fivePUpper_bound h)
    norm_num at a
    exact a
  · have a := And.intro (fivePHigherLower_bound h) (fivePHigherUpper_bound h)
    norm_num at a
    exact a
  · have a := And.intro (fiveDLower_bound h) (fiveDUpper_bound h)
    norm_num at a
    exact a
  · have a := And.intro (fiveDHigherLower_bound h) (fiveDHigherUpper_bound h)
    norm_num at a
    exact a
  · have a := And.intro (fiveFLower_bound h) (fiveFUpper_bound h)
    norm_num at a
    exact a
  · have a := And.intro (fiveFHigherLower_bound h) (fiveFHigherUpper_bound h)
    norm_num at a
    exact a
  · have a := And.intro (fiveGLower_bound h) (fiveGUpper_bound h)
    norm_num at a
    exact a
  · have a := And.intro (fiveGHigherLower_bound h) (fiveGHigherUpper_bound h)
    norm_num at a
    exact a

end Zitter.BoundElectron.Parity
