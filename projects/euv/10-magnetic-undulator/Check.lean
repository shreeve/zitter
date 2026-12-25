import Std

/- Magnetic undulator. Inputs and scope are documented in this directory. -/
namespace Route10
private theorem check (x : Rat) (h : x ≤ 2) : 0.702*100*x < 141 := by grind
#print axioms check
end Route10
