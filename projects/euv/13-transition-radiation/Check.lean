import Std

/- Resonant transition radiation. Inputs and scope are documented in this directory. -/
namespace Route13
private theorem check : (17:Rat)*29411/1000 < 500 ∧ (17:Rat)*29412/1000 ≥ 500 := by decide +kernel
#print axioms check
end Route13
