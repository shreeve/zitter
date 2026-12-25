import Std

/- Synchrotron bending magnet. Inputs and scope are documented in this directory. -/
namespace Route09
private theorem check : (0.01:Rat)/(2*3.14159) < 0.001592 := by decide +kernel
#print axioms check
end Route09
