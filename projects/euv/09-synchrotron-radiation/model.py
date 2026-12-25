"""Run from this directory. Physical assumptions are listed in README.md."""
import sys
sys.dont_write_bytecode=True
sys.path.insert(0, "../00-common")
from euv import *

def fraction_in_band(ec,n=600):
    # Integrate x*K tail over x first, then integrate the Bessel representation.
    l=photon/e/1.01/ec
    u=photon/e/.99/ec
    def integrand(t):
        v=cosh(t)
        return cosh(5*t/3)/v**3*((1+l*v)*exp(-l*v)-(1+u*v)*exp(-u*v))
    step=18/n
    return fsum(integrand((i+.5)*step) for i in range(n))*step/(8*pi/(9*sqrt(3)))
rows=[]
for GeV,B in product([.2,.3,.5,.75,1,1.5,2,3],[.3,.6,1,1.5,2,3]):
    g=GeV*1000/mc2
    rho=GeV/(.299792458*B)
    ec=1.5*h*c/(2*pi*e)*g**3/rho
    loss=4*pi/3*alpha*h*c/(2*pi*e)*g**4/rho
    band=fraction_in_band(ec)
    assert isclose(band,fraction_in_band(ec,1200),rel_tol=1e-9)
    watts=.5*loss*band*.01/(2*pi)*.5
    rows.append((GeV,B,rho,ec,loss,band,watts,goal/watts*.5))
rows.sort(key=lambda x:-x[-2])
save('results.csv','GeV field_T radius_m critical_eV loss_eV_per_turn band_fraction delivered_W required_current_A',rows)
