"""Run from this directory. Physical assumptions are listed in README.md."""
import sys
sys.dont_write_bytecode=True
sys.path.insert(0, "../00-common")
from euv import *

rows=[]
for seed,orders in [(864,(2,2,2,2)),(810,(15,)),(810,(3,5))]:
    wavelengths=[seed,seed/2,seed/4]
    for order in orders:
        wavelengths.append(wavelengths[-1]/order)
    assert wavelengths[-1]==13.5
    for drive,tr in product((1000,10000,100000),(1.,.5)):
        remaining=required_efficiency(drive,tr)/(.8*.5)
        rows.append((">".join(map(str,wavelengths)),drive,tr,drive*.8*.5,
                     remaining,remaining**(1/len(orders)),
                     deliver(drive*.8*.5*.1**len(orders),1,tr)))
save("results.csv","path_nm input_W transport after_two_W required_product "
     "required_geometric_mean delivered_at_10pct_each_W",rows)
