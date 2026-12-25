"""Run from this directory. Physical assumptions are listed in README.md."""
import sys
sys.dont_write_bytecode=True
sys.path.insert(0, "../00-common")
from euv import *

rows=[]
for KE,eff,t in product([1.75,6.66,129,800],[.0001,.001,.01,.1],[.99,.999,.9999]):
    n=ceil((KE-.1)/.0237)
    I=goal/(.5*eff*KE*1e6)
    rows.append((KE,eff,t,n,I,I*1e4,t**n))
save('results.csv','target_MeV conversion stage_transmission equivalent_stages required_A pC_per_100MHz_pulse retained',rows)
