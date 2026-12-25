import Std

/- Cascaded frequency conversion. Inputs and scope are documented in this directory. -/
namespace Route22
private theorem check : (100000 : Rat) * (8/10) * (1/2) * (39/100)^4 * (1/2) < 500 ∧
    500 ≤ (100000 : Rat) * (8/10) * (1/2) * (40/100)^4 * (1/2) := by decide +kernel
#print axioms check
end Route22
