"""Test the analytic inequalities, compare independent integrals, and stress assumptions."""
import model as m
from model import *
from numpy.polynomial.legendre import leggauss

# Independent direct 2D Gauss-Legendre integration without completing squares.
def check_integral(v):
    L=v['laser_nm']*1e-9
    w,r=v['waist_um']*1e-6,v['e_rms_um']*1e-6
    D=root(L/lam)
    beta=(D*D-1)/(D*D+1)
    sd=v['laser_rms_frac']
    C=((1+1/D**2)*2*pi/lam*beta*c*v['e_rms_ps']*1e-12)**2
    A=1/(1+2*(r/w)**2)
    H=(2*pi*r/(lam*D))**2*A
    p0=Pavg*N*sig*2/(pi*w*w)*D*D
    # Coordinate transform x = sqrt(C) * ((1-y/2)*s-y/2).
    xy,yw=leggauss(110)
    y=16/H*(xy+1)
    assert max(y)<.010
    x=xy[:,None]*9
    S=(x/root(C)+y/2)/(1-y/2)
    R=1-y*beta/(1+beta)
    ok=(abs(S)<=.005)&((1+S)*R>=a)&((1+S)*R<=b)
    integrand=np.exp(-H*y*(2-y)*(1+S)**2-x*x-.5*(S/sd)**2)*ok
    integrand*=.375*(1+(1-y)**2)*R/(1-y/2)
    integral=9*16/H/root(C)*np.sum(integrand*yw[:,None]*yw[None,:])/(root(2*pi)*sd*(1-v['truncloss']))
    return (p0*(N-1)*A*A*integral/v['extra_b1_W']-1)

def check_caps():
    for Lnm, T,K,S,U,V,bound in [(1030,1.11,66000,.020,140,30,.175),(10600,11.4,675000,.0019,1490,9.5,.517)]:
        L=Lnm*1e-9
        D=root(L/lam)
        beta=(D**2-1)/(D**2+1)
        ell=beta/(1+beta)*c*3.e-12*1e6
        tests=[Pavg*N*sig*2*1e12*D**2/pi,(N-1)*.75*D**2/(1.94*(2*pi*1e-6/lam)**2),
               root(2)*lam/(.98*beta*(1+1/D**2)*L*.9999),L*1e6*ell/pi,.3*ell/((D-1/D)/2)]
        assert all(x<y for x,y in zip(tests[:3],[T,K,S]))
        assert tests[3]>U and tests[4]>V
        assert T*.03/U+T*K*S/(2*U*V)<bound
        print('physical coefficients T,K,S,U,V',Lnm,tests)
    for line in csv.DictReader(open('screen.csv')):
        v={k:float(x) for k,x in line.items()}
        assert v['inband_b1_W'] < (.175 if v['laser_nm']==1030 else .517)

if __name__=='__main__':
    check_caps()
    for L,w,r in [(1030,15,7),(10600,50,4),(1030,40,10),(10600,120,10)]:
        v=run(L,w,r)
        err=check_integral(v)
        print('relative difference',L,w,err)
        assert abs(err)<1.e-6
    rows=[]
    for L,te,eps in product([1030,10600],[3.,1.,.3,.1,.03],[.3,.03]):
        ok=[]
        for t in [.03,.05,.1,.15,.2,.3,.5,.7,1.,1.5,2.,3.,4.,5.,7.,10.,15.,20.,30.]:
            v=run(L,50,10,t,eps_um=eps,teps=te,coarse=True)
            if v['truncloss']>1e-4:continue
            # choose smallest near-waist geometry permitted by these screens
            w=max(50*root(v['collision_rms_mm']/v['rayleigh_mm']),50*v['a0']/.10)
            r=10*root(v['collision_rms_mm']/v['beta_star_mm'])
            u=run(L,w,r,t,eps_um=eps,teps=te)
            ok.append(dict(eps_rms_um=eps,peak_current_A=Q/(te*1e-12*root(2*pi)),**u))
        best=max(ok,key=lambda x:x['delivered_b1_W'])
        rows.append(best)
        print('edge',L,te,eps,*(round(best[k],5) for k in ['waist_um','e_rms_um','laser_rms_ps','delivered_b1_W','phase_only_b_req']))
    save('stress',rows)

    # Per-electron energy consistency. detuning range represents a center-frequency
    # condition for fixed direction and the specified pump frequency range.
    gates=[]
    for L in [1030,10600]:
        for pump in [0,.005]:
            hi=1e6*energy(L*1e-9/(1-pump),.99*lam)
            lo=1e6*energy(L*1e-9/(1+pump),1.01*lam)
            frac=1-(1+pump)*1.01*lam/(L*1e-9)
            gates.append(dict(laser_nm=L,relative_pump_halfwidth=pump,window_eV=hi-lo,
               required_eV=500*frac/eta/I,ideal_current_floor_A=500*frac/eta/(hi-lo),
               tracking_ceiling_W=(hi-lo)*I*eta/frac))
    save('energy',gates)
    # Deliberately favorable unphysical stress of current: more identical bunches
    # while keeping average laser power and both duty-integrated profiles fixed.
    for L,w,r in [(1030,15,7),(10600,50,4)]:
        orig=run(L,w,r)
        m.f*=5
        fast=run(L,w,r)
        assert abs(fast['inband_b1_W']/orig['inband_b1_W']-1) < 1e-12
        m.f/=5
        print('best grid',L,'b for 1 mW delivered',root((.001/eta-orig['inc_W'])/orig['extra_b1_W']))
