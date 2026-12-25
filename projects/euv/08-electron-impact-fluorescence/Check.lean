import Std

/- Electron-impact fluorescence. Inputs and scope are documented in this directory. -/
namespace Route08
private theorem check : (23 : Rat)*21700/1000 < 500 := by decide +kernel
#print axioms check
end Route08
