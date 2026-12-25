"""Run from this directory. Physical assumptions are listed in README.md."""
import sys
sys.dont_write_bytecode=True
sys.path.insert(0, "../00-common")
from euv import *

print('nm',h*c/(.75*9*13.6057*e)*1e9)
rows=[]
for spatial,tr,rate in product([.75,1],[.1,.3,.5,1],[10000,50000,100000,200000,300000]):
    rows.append((spatial,tr,rate,deliver(.006*rate,spatial,tr),ceil(goal/(.006*tr*spatial)),goal/photon/(spatial*tr)))
save('results.csv','spatial_fraction transfer assumed_Hz delivered_W required_Hz transitions_per_s',rows)
