"""Run from this directory. Physical assumptions are listed in README.md."""
import sys
sys.dont_write_bytecode=True
sys.path.insert(0, "../00-common")
from euv import *

rows=[]
for duty,tr in product([.001,.01,.1,1],[.1,.5,1]):
    I=.1*goal/(.017*tr)
    rows.append((duty,tr,.017*duty*tr,I,15e6*I,I/duty))
save('results.csv','duty transfer delivered_W required_average_A beam_W required_peak_A',rows)
