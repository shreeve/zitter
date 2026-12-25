"""Run from this directory. Physical assumptions are listed in README.md."""
import sys
sys.dont_write_bytecode=True
sys.path.insert(0, "../00-common")
from euv import *

P=1.8e11*photon
save("results.csv","emitters transfer delivered_W required_emitters",[(n,tr,n*P*tr,ceil(goal/(P*tr))) for n,tr in product([1,10,1000,1000000],[.2,.5,1])])
