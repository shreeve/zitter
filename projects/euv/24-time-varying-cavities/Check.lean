import Std

/- Time-varying optical cavities. Inputs and scope are documented in this directory. -/
namespace Route24
private theorem steps : (101/100 : Rat)^417 < 64 ∧ 64 ≤ (101/100 : Rat)^418 := by
  decide +kernel
#print axioms steps

private theorem check : (864 : Rat) / (135/10) = 64 ∧
    (1000 : Rat) / 64 = 15625/1000 ∧ (1000 : Rat) * 63 / 64 = 984375/1000 := by decide +kernel
#print axioms check
end Route24
