"""Run from this directory. Physical assumptions are listed in README.md."""
import sys
sys.dont_write_bytecode=True
sys.path.insert(0, "../00-common")
from euv import *

rows=[]
for mult,transfer,duty in product([1,2,4,8,10],[62/702,124/702,.3,.5,.75],[.25,.5,1]):
    rows.append((mult,transfer,duty,deliver(702*mult*duty,1,transfer),goal/(transfer*duty)))
save('results.csv','source_multiplier transfer duty delivered_W required_hemisphere_W',rows)
