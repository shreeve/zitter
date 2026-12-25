import Std

/- Multicolor phase-matched harmonics. Inputs and scope are documented in this directory. -/
namespace Route23
private theorem check : (13365 : Rat) * 119 ≤ 1593000 ∧ 1593000 ≤ (13635 : Rat) * 117 ∧
    (100000 : Rat) * 3 / 1000000 * (1/2) = 15/100 := by decide +kernel
#print axioms check
end Route23
