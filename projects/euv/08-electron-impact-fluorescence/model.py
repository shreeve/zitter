"""Run from this directory. Physical assumptions are listed in README.md."""
import sys
sys.dont_write_bytecode=True
sys.path.insert(0, "../00-common")
from euv import *

rows=[]
for yield_u,tr in product([16,23],[.1,.5,1]):
    I=goal/(yield_u*.001*tr)
    rows.append((yield_u,tr,I,10000*I,15*yield_u*1e-6*tr))
save('results.csv','uW_per_mA transfer required_A hypothetical_beam_W tube_delivered_W',rows)
