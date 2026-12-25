/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCertVerify
import Zitter.BoundPlasmaScaleCharge

/-!
# Second-shell estimates for coupling between 0.7 and 1
-/

noncomputable section

namespace Zitter.BoundElectron.Parity

open Real Set MeasureTheory Filter Topology

open scoped NNReal

variable {a b c d E e k r s t x y z u v R : ℝ}
variable {A D P Q V F G U H W Z : ℝ → ℝ}
variable {μ : Measure ℝ≥0} [IsFiniteMeasure μ]

variable {σ δ w X : ℝ} {n m l : ℕ}

namespace Cert


def floorG : Witness where
  p :=
    [55511151231257829376, 27710246015820787712, 7180775204341542912, 1446243950239756800,
     195200148218721920, 24275719329184892]
  q :=
    [14874174122764138496, 1904298916003521536, 521045281516204352, 66555844993343488,
     8329329215257349]
  num :=
    [10002268381116211200000, -3077621040343449600000, 430866945648082944000,
     -35905578804006912000, 1951390152391680000, -70959641905152000, 1689515283456000,
     -24135932620800, 158789030400]
  den :=
    [10002268381116211200000, 6924647340772761600000, 2354380095862738944000,
     523195576858386432000, 85303626661693440000, 10856825211488256000, 1120148632931328000,
     96012739965542400, 6948290392243200, 428906814336000, 22706831347200, 1032128697600,
     40138338240, 1323241920, 36352800, 807840, 13770, 162, 1]
  nodes := []
  cuts := [512]

theorem floorG_checked :
    verify floorG (-1) (-2) 10000000000 10000000000 43700000000
      (14999999999) 10000000000000000 0 = true := by decide +kernel

def ceilingG : Witness where
  p :=
    [7116567387175960576, -7624151842385756160, -4863881068524346368, -1429554458997279488,
     -329182186904283136, -41854266932561600, -7684058450371025]
  q :=
    [4150737606756839424, -2306008036957364736, -122357240507275616, -63501969900260256,
     -7621438801998259, -1378833359982668]
  num :=
    [30006805143348633600000, -10002268381116211200000, 1538810520171724800000,
     -143622315216027648000, 8976394701001728000, -390278030478336000, 11826606984192000,
     -241359326208000, 3016991577600, -17643225600]
  den :=
    [30006805143348633600000, 20004536762232422400000, 6539944710729830400000,
     1395188204955697152000, 217998157024327680000, 26538906072526848000,
     2613680143506432000, 213361644367872000, 14668613050291200, 857813628672000,
     42890681433600, 1834895462400, 66897230400, 2058376320, 52509600, 1077120, 16830, 180,
     1]
  nodes := [(153, 169)]
  cuts := [512]

theorem ceilingG_checked :
    verify ceilingG (1) (-1) 10000000000 4900000000 27900000000
      (5000000000) 10000000000000000 1 = true := by decide +kernel

theorem bracketG (h : z ∈ Ioo (0 : ℝ) 1) (i : z ∈ Icc (0.7 : ℝ) 1) :
    4.37 ≤ scaledLength z (-2) 0 ∧ scaledLength z (-1) 1 < 2.79 := by
  have b := verify_absence (δ := 4.37) (a := 14999999999 / 10000000000)
    floorG_checked (z := z) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith only [i.1]) h.2
    (by norm_num; rw [abs_of_pos h.1]; exact i.2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [margin]) (by norm_num [margin])
  have u := verify_upper (δ := 2.79) ceilingG_checked (z := z)
    (by norm_num) (by norm_num [freeScale]) (by norm_num) (by norm_num)
    (.inr ⟨h.1,by norm_num⟩) h.2
    (by norm_num; linarith only [pow_le_pow_left₀ (by norm_num) i.1 2])
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by simpa [scaledLength] using b,by simpa [scaledLength] using u⟩

end Cert

end Zitter.BoundElectron.Parity
