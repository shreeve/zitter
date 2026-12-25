"""Run from this directory. Physical assumptions are listed in README.md."""
import sys
sys.dont_write_bytecode=True
sys.path.insert(0, "../00-common")
from euv import *

seed=800.
ncrit=pi/(2.81794032e-15*(seed*1e-9)**2)
tau=30e-15
intensity=1e18  # W/m²
ion=13.5984*e

def slip(w,p,dn):
    x=seed/w
    return (dn+p/(x+sqrt(x*x-p)))/(x-1)

rows=[]
for (phase,group),density in product([(0,0),(4e-5,4e-5),(4e-5,8e-5)],(1e24,1e25,1e26)):
    dn,dg=phase*density/1e25,group*density/1e25
    p=density/ncrit
    s=slip(13.5,p,dn)
    lo,hi=slip(band_lo_nm,p,dn),slip(band_hi_nm,p,dn)
    assert 0<lo<s<hi<1
    length=c*tau/(dg+s)
    x=seed/13.5
    kz=sqrt(x*x-p)
    bandwidth=(.441*seed*1e-9/(c*tau))*(dg+s)/(x*(s+p/(kz*(x+kz))))
    ratio=density*length*ion/(intensity*tau)
    rows.append((density/1e6,dn,dg,p,s,lo,hi,(hi-lo)*length/c*1e15,
                 length,bandwidth,ratio,goal/.5*(1+ratio),
                 required_efficiency(1e5,.5)*(1+ratio)))
save("results.csv","density_cm3 phase_offset group_offset p one_minus_b "
     "min_slip max_slip timing_span_fs length_m fractional_FWHM "
     "ionization_per_witness total_W_if_unit_yield yield_needed_at_100kW",rows)

# Hold phase index, density and intensity fixed. Vary duration and group delay.
# B = scale * (ng-b), R = cost / (ng-b). B is a fractional width.
density=1e25
dn=4e-5
p=density/ncrit
x=seed/13.5
s=slip(13.5,p,dn)
kz=sqrt(x*x-p)
cost=density*c*ion/intensity
rows=[]
for duration_fs in (15,30,60,100):
    duration=duration_fs*1e-15
    scale=.441*seed*1e-9/(c*duration)/(x*(s+p/(kz*(x+kz))))
    for width in (.005,.01,.015,.02):
        dg=width/scale-s
        length=c*duration/(dg+s)
        ratio=cost/(dg+s)
        tr=.5
        band=gaussian_band(13.5,13.5*width)
        # Fraction of incident pump energy spent producing ionization potential.
        for utilization in (1.,.25):
            probe=1e5/(1+ratio/utilization)
            delivered=deliver(probe,band,tr)
            rows.append((duration_fs,width,dg,length,ratio,ratio*width,band,
                         utilization,probe,delivered,goal/delivered))
save("tradeoff.csv","duration_fs fractional_FWHM required_group_offset length_m "
     "ionization_per_witness cost_width_product gaussian_band ionization_utilization "
     "witness_W trial_delivered_W required_mode_energy_per_witness",rows)

# A dilute ground-state hydrogen check. Bound every undamped oscillator
# by placing its static contribution at the first dipole resonance.
a0=5.291772109e-11
q=(121.6/seed)**2
rows=[]
for density in (1e24,1e25,1e26):
    static=2*pi*density*4.5*a0**3
    dn_max=static/(1-q)
    dg_max=dn_max*(1+q)/(1-q)
    slip_max=slip(13.5,density/ncrit,dn_max)+dg_max
    ratio_min=density*c*ion/(intensity*slip_max)
    rows.append((density/1e6,static,dn_max,dg_max,ratio_min,
                 deliver(1e5/(1+ratio_min),1,.5),goal*2*(1+ratio_min)))
save("hydrogen.csv","density_cm3 static_offset phase_max group_max "
     "cost_min ceiling_W_at_100kW minimum_input_W",rows)
