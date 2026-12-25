/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCertCatalogue

/-!
# Precision and binding tests for an explicit list of reference values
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

/-- Input data only. Units here are ten-thousandths. The transcription
is from the Fe rows in Table I of Xie, Wang and Janev, Phys. Plasmas 21
(2014), 063304. The comparisons do not assume any accuracy guarantee. -/
def reference4 : List ℕ :=
  [8343, 32048, 45047, 45342, 71154, 88105, 88549, 109274, 109412, 126022,
   146455, 147002, 171764, 171961, 200518, 200612, 196633, 220113, 220861,
   249374, 249618, 282328, 282449]

/-- Nearest values in units of ten-thousandths for all 25 lines. -/
def rounded4 : List ℕ :=
  [8357, 31958, 45066, 45353, 71157, 88105, 88550, 109274, 109415, 126024,
   146412, 147004, 171769, 171964, 200524, 200616, 196576, 220131, 220869,
   249380, 249626, 282330, 282450, 318913, 318982]

def Line.close (s : ℕ) (w : Line × ℕ) : Bool :=
  decide (100 * w.2 < w.1.lo + s ∧ w.1.hi ≤ 100 * w.2 + s)

def Line.far (s : ℕ) (w : Line × ℕ) : Bool :=
  decide (100 * w.2 + s < w.1.lo ∨ w.1.hi + s ≤ 100 * w.2)

theorem Line.close_bound {r : Line} {s p : ℕ} (v : r.valid z) (w : Line.close s (r, p)) :
    |r.delta z - (p : ℝ) / 10000| < (s : ℝ) / 1000000 := by
  simp only [Line.close,decide_eq_true_eq] at w
  have a : 100 * (p : ℝ) < r.lo + (s : ℝ) := by exact_mod_cast w.1
  have b : (r.hi : ℝ) ≤ 100 * (p : ℝ) + s := by exact_mod_cast w.2
  rw [abs_lt]
  constructor <;> linarith only [a,b,v.1,v.2]

theorem Line.far_bound {r : Line} {s p : ℕ} (v : r.valid z) (w : Line.far s (r, p)) :
    (s : ℝ) / 1000000 < |r.delta z - (p : ℝ) / 10000| := by
  simp only [Line.far,decide_eq_true_eq] at w
  rw [lt_abs]
  rcases w with w|w
  · have a : 100 * (p : ℝ) + s < (r.lo : ℝ) := by exact_mod_cast w
    left
    linarith only [a,v.1]
  have a : (r.hi : ℝ) + s ≤ 100 * (p : ℝ) := by exact_mod_cast w
  right
  linarith only [a,v.2]

def audit := ironTable.zip reference4

theorem audit_counts :
    audit.length = 23 ∧ (audit.filter (Line.close 50)).length = 2 ∧
    (audit.filter (Line.far 50)).length = 21 ∧
    (audit.filter (Line.far 100)).length = 20 ∧
    (audit.filter (Line.far 1000)).length = 7 := by decide +kernel

theorem iron_rounding (h : Iron z) :
    rounded4.length = ironTable.length ∧
    ∀ w ∈ ironTable.zip rounded4, |w.1.delta z - (w.2 : ℝ) / 10000| < 0.00005 := by
  have a : ∀ w ∈ ironTable.zip rounded4, Line.close 50 w = true := by decide +kernel
  refine ⟨by decide +kernel,?_⟩
  rintro ⟨r,p⟩ i
  have c := Line.close_bound (iron_catalogue h r (List.of_mem_zip i).1) (a _ i)
  norm_num at c ⊢
  exact c

theorem iron_difference (h : Iron z) (s : ℕ) :
    ∀ w ∈ audit.filter (Line.far s),
      (s : ℝ) / 1000000 < |w.1.delta z - (w.2 : ℝ) / 10000| := by
  rintro ⟨r,p⟩ i
  obtain ⟨u,t⟩ := List.mem_filter.mp i
  exact Line.far_bound (iron_catalogue h r (List.of_mem_zip u).1) t

theorem iron_agreement (h : Iron z) (s : ℕ) :
    ∀ w ∈ audit.filter (Line.close s),
      |w.1.delta z - (w.2 : ℝ) / 10000| < (s : ℝ) / 1000000 := by
  rintro ⟨r,p⟩ i
  obtain ⟨u,t⟩ := List.mem_filter.mp i
  exact Line.close_bound (iron_catalogue h r (List.of_mem_zip u).1) t

end Zitter.BoundElectron.Parity
