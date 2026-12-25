import Std

/- Solid high harmonics. Inputs and scope are documented in this directory. -/
namespace Route06
private theorem check : (13.365:Rat)*59 ≤ 800 ∧ (13.635:Rat)*59 ≥ 800 ∧ (73:Rat)>13.635 := by decide +kernel
#print axioms check
end Route06
