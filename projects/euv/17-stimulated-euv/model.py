"""Run from this directory. Physical assumptions are listed in README.md."""
import sys
sys.dont_write_bytecode=True
sys.path.insert(0, "../00-common")
from euv import *

rows=[]
for rate,tr,eff in product([2,20000,2000000],[.5,1],[.001,.01,.1,1]):
    rows.append((rate,tr,eff,goal/(tr*rate),deliver(.05*rate,eff,tr),goal/(.05*eff*tr)))
save('results.csv','Hz transfer conversion required_EUV_J_per_pulse hypothetical_W required_Hz',rows)
