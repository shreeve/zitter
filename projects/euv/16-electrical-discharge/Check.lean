import Std

/- Electrical discharge. Inputs and scope are documented in this directory. -/
namespace Route16
private theorem check (gain : Rat) (h : gain ≤ 8) : 62*gain < 500 := by grind
#print axioms check
end Route16
