"""Screen for a pre-bunched electron beam scattering a weak counterpropagating laser.
SI units internally. No particle tracking or self-consistent gain. See README.
"""
import csv, math
from itertools import product
import numpy as np
from scipy.integrate import quad
from scipy.special import ndtr
from scipy.constants import c, h, e, physical_constants as pc
sig=pc['Thomson cross section'][0]
mc2=pc['electron mass energy equivalent in MeV'][0]
lam=13.5e-9
E=h*c/lam
Pavg=710000.
f=1e8
Q=77e-12
N=Q/e
I=Q*f
eta=.5
pi=math.pi
root=math.sqrt
a,b=1/1.01,1/.99

def save(name,rows):
    with open(name+'.csv','w',newline='') as out:
        w=csv.DictWriter(out,fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)

def energy(L,wl):
    d=root(L/wl)
    return mc2*((d+1/d)*.5-1)

def run(Lnm,wum,rum,tps=3.,eps_um=.3,dp=.001,teps=3.,coarse=False):
    # w = 1/e^2 laser intensity radius, r = electron rms in each transverse axis.
    L,w,r,t,eps,te=Lnm*1e-9,wum*1e-6,rum*1e-6,tps*1.e-12,eps_um*1e-6,teps*1e-12
    D=root(L/lam)
    gam=(D+1/D)/2
    beta=(D*D-1)/(D*D+1)
    u=beta/(1+beta)
    z=beta*c*te
    k=2*pi/lam
    q=k*(1+1/D**2)
    # The Gaussian spectrum is truncated at |s|<=0.005 and normalized in energy.
    sd=L/(4*pi*c*t)
    cut=.005
    norm=ndtr(cut/sd)-ndtr(-cut/sd)
    A=1/(1+2*(r/w)**2)
    B=1/(1+4*(r/w)**2)
    H=(k*r/D)**2*A
    C=(q*z)**2
    p0=Pavg*N*sig*2/(pi*w*w)*D*D
    # Envelope ignores longitudinal dephasing. rE = 1-u*y <= 1.
    # y <= 0.04 and (1+s)^2 (2-y) >= 1.94 in the passband.
    env_i=p0*B*.03
    env_c=p0*(N-1)*A*A*.75/(1.94*H)
    ymax=(1-a/(1+cut))/u
    assert ymax<.04 and u>=.49
    # integrate exactly in s for fixed y, then numerically over y
    def fn(y,coh):
        re=1-u*y
        lo=max(-cut,a/re-1)
        hi=min(cut,b/re-1)
        if lo>=hi:return 0.
        pre=3/8*(1+(1-y)**2)*re
        if not coh:return pre*(ndtr(hi/sd)-ndtr(lo/sd))/norm
        # Complete square in H*y*(2-y)*(1+s)^2 + C*((1-y/2)*s-y/2)^2.
        g=H*y*(2-y)
        j=1-y*.5
        v=1/(1+2*sd**2*(g+C*j*j))
        mean=2*sd**2*v*(C*j*y/2-g)
        st=sd*root(v)
        pen=g*(1+mean)**2+C*(j*mean-y/2)**2+.5*(mean/sd)**2
        return pre*root(v)*math.exp(-pen)*(ndtr((hi-mean)/st)-ndtr((lo-mean)/st))/norm
    if not coarse:
        def integrate(coh):
            scale=min(1/H,sd+1/root(C)) if coh else .01
            knots=[x*scale for x in (.01,.1,1,3,10,30,100) if x*scale<ymax]
            knots.extend(x for x in ((1-a)/u,(1-a/(1-cut))/u) if 0<x<ymax)
            return quad(lambda y:fn(y,coh),0,ymax,points=knots,epsabs=1.e-20,epsrel=1e-9,limit=180)[0]
        inc=p0*B*integrate(False)
        extra=p0*(N-1)*A*A*integrate(True)
        assert 0<inc<=env_i and 0<extra<=env_c
    else: inc=extra=math.nan
    # Diagnostic scales only, not corrections to the frozen model.
    ang=eps/(beta*gam*r)
    beta_star=r/ang
    zr=pi*w*w/L
    interaction=beta*c*root(t*t+te*te)/(1+beta)
    drift1=1/q*gam*gam/dp # e^-1 loss in coherent power, paraxial drift
    ipeak=Pavg/f/(math.sqrt(2*pi)*t)*2/(pi*w*w)
    a0=.855*(L*1e6)*root(ipeak/1e22)
    return dict(laser_nm=Lnm,waist_um=wum,e_rms_um=rum,laser_rms_ps=tps,e_rms_ps=teps,
        energy_MeV=energy(L,lam),pitch_nm=2*pi/q*1e9,laser_rms_frac=sd,
        truncloss=1-norm,angle_mrad=ang*1e3,rayleigh_mm=zr*1e3,beta_star_mm=beta_star*1e3,
        collision_rms_mm=interaction*1e3,drift_e_mm=drift1*1e3,
        a0=a0,coh_rms_angle_mrad=1000/(k*r*root(2*A)),inc_W=inc,extra_b1_W=extra,
        inband_b01_W=inc+.01*extra,inband_b1_W=inc+extra,delivered_b1_W=eta*(inc+extra),
        generous_W=env_i+env_c,phase_only_b_req=root(max(0,500/eta-inc)/extra),
        energy_window_eV=1e6*(energy(L,.99*lam)-energy(L,1.01*lam)))
def main():
    print("E_eV, photon demand, charge rate, current",E/e,500/E,N*f,I)
    rows=[run(x,w,r,t) for x,w,r in [(1030,40,10),(10600,120,10),(1030,10,1),(10600,40,1)] for t in (3.,30.)]
    save('cases',rows)
    for r in rows:
        print(*(f'{r[k]:.5g}' for k in ('laser_nm','waist_um','e_rms_um','laser_rms_ps','energy_MeV','pitch_nm','inc_W','extra_b1_W','generous_W','energy_window_eV','drift_e_mm','beta_star_mm','collision_rms_mm')))
    # Favorable screen requiring only one rms length of near-waist overlap.
    search=[]
    for x,w,r,t in product([1030,10600], [5,7,10,15,20,30,40,50,70,100,120,160,200,300,500],
                           [.25,.5,.75,1,1.5,2,3,4,5,7,10,15,20,30,40,60,80,100], [.3,1,3,10,30]):
        v=run(x,w,r,t,coarse=True)
        z=v['collision_rms_mm']
        if (v['rayleigh_mm']<z or v['beta_star_mm']<z or v['a0']>.1 or
             v['truncloss']>1e-4): continue
        search.append(run(x,w,r,t))
    save('screen',search)
    for L in (1030,10600):
        candidates=[v for v in search if v['laser_nm']==L]
        best=max(candidates,key=lambda v:v['delivered_b1_W'])
        print('screen',L,len(candidates), 'max envelope',max(v['generous_W'] for v in candidates),best)
if __name__=='__main__':main()
