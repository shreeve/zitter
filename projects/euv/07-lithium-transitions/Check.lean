import Std

/- Lithium transitions. Inputs and scope are documented in this directory. -/
namespace Route07
private theorem check (n : Nat) : 3*n ≥ 500000 ↔ n ≥ 166667 := by omega
#print axioms check
end Route07
