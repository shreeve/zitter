"""Independent 1D scale test. It does not reproduce the time-dependent 3D FEL code."""
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,'../00-common')
from euv import *

def length(period,K,peak,rms,spread):
    gamma=sqrt(period*(1+K*K/2)/(2*wl))
    rho=(peak/17000/(8*pi**2)*(K*coupling(K)/(1+K*K/2))**2*gamma*(wl/rms)**2)**(1/3)
    lg0=period/(4*pi*sqrt(3)*rho)
    return gamma*mc2,rho,lg0,lg0*(1+(spread/rho)**2)

def scan():
    rows=[]
    for p,K,amp,size,spread in product([.01,.015,.02,.028],[.7,1.2,1.656,2],[350,700,1000],[50,100,150],[.0003,.00112,.002]):
        energy,rho,cold,warm=length(p,K,amp,size*1e-6,spread)
        field=K/(.934*100*p)
        # extraction of rho at saturation is only a heuristic
        guess=energy*1e6*.00975*rho
        emit=wl*(energy/mc2)/(4*pi)
        slip=20*warm/p*wl/c
        rows.append((p,K,amp,size,spread,energy,field,rho,cold,warm,20*warm,slip*1e15,emit*1e6,guess,goal/guess))
    save('gain.csv','period_m K peak_A rms_um spread total_MeV field_T rho cold_length_m gain_length_m twenty_lengths_m slippage_fs emittance_scale_um heuristic_source_W required_net_fraction',rows)
    print('resonance using rounded planar-equivalent K',resonant_nm(.800,.028,1.656))
    print('magnetic length, line length including gaps',18*4.9,18*4.9+17*1.12)
    print('reference',length(.028,1.656,700,100e-6,.00112))
    print('delivery at centered 2 percent optical width, then displaced by half band')
    for offset in [0,.135]:
        print(14400*.8*.7**5*.5*gaussian_band(13.5+offset,.27))
    # Compact 1D screen does not select acceptable designs on its own.
    shortlist=[r for r in rows if r[10]<=30 and r[6]<=1.5 and r[7]>=r[4] and r[-1]<=.10]
    print('screened at <=30 m, <=1.5 T, spread <= rho, <=10% required net fraction',len(shortlist),'of',len(rows))
    if shortlist:print('shortest by this proxy',min(shortlist,key=lambda r:r[10]))
if __name__=='__main__':scan()
