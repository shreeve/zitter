"""Run from this directory. Physical assumptions are listed in README.md."""
import sys
sys.dont_write_bytecode=True
sys.path.insert(0, "../00-common")
from euv import *

rows=[]
for share,rate,eff in product([.01,.1,1],[1e3,1e5,1e6],[1e-5,.001,.01]):
    rows.append((share,rate,eff,deliver(30e-6*rate,share,.5),goal/(30e-6*share*.5),goal/(eff*.5)))
save("results.csv","assumed_band_share Hz assumed_drive_to_band delivered_W required_Hz required_drive_W",rows)
