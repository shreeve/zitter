import Std

/- Photon acceleration with a flying focus. Inputs and scope are documented in this directory. -/
namespace Route21
private theorem check (shots : Rat)
    (output : 500 ≤ shots * (43 / 1000000) * (1 / 2)) :
    130000000 < shots * (56 / 10) := by grind
#print axioms check
end Route21
