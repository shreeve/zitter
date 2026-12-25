import Std

/- Free-electron laser. Inputs and scope are documented in this directory. -/
namespace Route01
private theorem check (f : Rat) : 14400*f ≥ 500 ↔ f ≥ 5/144 := by grind
#print axioms check
end Route01
namespace Route01
private theorem spectralFloor (f : Rat)
    (h : 14400 * 0.5 * 0.8 * 0.7^5 * f ≥ 500) : f > 0.516 := by grind
#print axioms spectralFloor
end Route01
