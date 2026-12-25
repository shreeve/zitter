/-
Copyright (c) 2026 Steve Shreeve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steve Shreeve
-/
import Zitter.BoundCertVerify
import Zitter.BoundPlasmaScaleCharge

/-!
# Second-shell estimates for coupling between 0.185 and 0.22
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


def floorD : Witness where
  p :=
    [14286959374938615808, 6800213568333966336, 1800897778858756864, 348382329394737792,
     46411797049533672, 5563165965775613]
  q :=
    [3582768143748429824, 461518129326622656, 120420875680089696, 15297762088984680,
     1840057984942498]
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

theorem floorD_checked :
    verify floorD (-1) (-2) 10000000000 484000000 45333000000
      (14999999999) 10000000000000000 0 = true := by decide +kernel

def ceilingD : Witness where
  p :=
    [3654889964193937620992, -3308936957074314625024, -2094479694480492199936,
     -660894400473993838592, -150877478173031956480, -25709566727046070272,
     -3291589011844781056, -223999103229801632, -35533986818730704]
  q :=
    [1843350369285304221696, -907330247297109983232, -47534706018132549632,
     -25953504657439551488, -3995088832719187456, -513804998923945856, -35055875273103428,
     -5556962486042083]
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
  nodes := [(172, 190)]
  cuts := [2048]

theorem ceilingD_checked :
    verify ceilingD (1) (-1) 10000000000 342250000 31973000000
      (5000000000) 10000000000000000 1 = true := by decide +kernel

theorem bracketD (h : z ∈ Ioo (0 : ℝ) 1) (i : z ∈ Icc (0.185 : ℝ) 0.22) :
    4.5333 ≤ scaledLength z (-2) 0 ∧ scaledLength z (-1) 1 < 3.1973 := by
  have b := verify_absence (δ := 4.5333) (a := 14999999999 / 10000000000)
    floorD_checked (z := z) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith only [i.1]) h.2
    (by norm_num; linarith only [pow_le_pow_left₀ h.1.le i.2 2])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [margin]) (by norm_num [margin])
  have u := verify_upper (δ := 3.1973) ceilingD_checked (z := z)
    (by norm_num) (by norm_num [freeScale]) (by norm_num) (by norm_num)
    (.inr ⟨h.1,by norm_num⟩) h.2
    (by norm_num; linarith only [pow_le_pow_left₀ (by norm_num) i.1 2])
    (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by simpa [scaledLength] using b,by simpa [scaledLength] using u⟩

end Cert

end Zitter.BoundElectron.Parity
