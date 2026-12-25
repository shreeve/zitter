"""Run from this directory. Physical assumptions are listed in README.md."""
import sys
sys.dont_write_bytecode=True
sys.path.insert(0, "../00-common")
from euv import *

rows=[]
for ratio,hz,tr in product([1,8.4],[120,1000,10000],[.5,1]):
    I=4.376e-12*ratio*11.424e9*250e-9*hz
    rows.append((ratio,hz,tr,I,129e6*I,goal/(129e6*I*tr)))
save('results.csv','charge_factor repetition_Hz transfer average_A beam_W required_fraction',rows)
