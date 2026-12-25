"""Regenerate the three-point and extremum interpolation summary from CXRO."""
from pathlib import Path
from hashlib import sha256
import sys,tarfile,subprocess,tempfile
from euv import *

def make(archive):
    if sha256(Path(archive).read_bytes()).hexdigest()!='e8fbbea874f23a9cef8e8feb8eea0ea7ace68874d8f8738377b1028e312189c6':
        raise ValueError('Review the updated CXRO tables before using them')
    data=[]
    with tarfile.open(archive) as tf:
        for name in sorted(tf.getnames()):
            if not name.endswith('.nff'): continue
            lines=tf.extractfile(name).read().decode('latin1').splitlines()[1:]
            samples=[]
            for l in lines:
                try: x,y,z=map(float,l.split()[:3])
                except ValueError: continue
                if 65<x<120 and y!=-9999:samples.append((x,y,z))
            samples.sort()
            def point(E):
                for (a,u,v),(b,w,z) in zip(samples,samples[1:]):
                    if a<=E<=b and a<b:
                        return (u+(w-u)*(E-a)/(b-a),v+(z-v)*(E-a)/(b-a))
                raise ValueError(name)
            E=photon/e
            low,high=E/1.01,E/.99
            f1,f2=point(E)
            values=[point(low)[0],point(high)[0]]+[y for x,y,z in samples if low<x<high]
            knots=[point(low),point(high)]+[(y,z) for x,y,z in samples if low<x<high]
            assert min(z for y,z in knots)>0
            data.append((name[:-4].capitalize(),f1,f2,min(values),max(values),max(0,max(-y/z for y,z in knots))))
    assert len(data)==len(set(x[0] for x in data))==92
    save('factors.csv','element center_f1 center_f2 minimum_band_f1 maximum_band_f1 maximum_band_ratio',data)
if __name__=='__main__':
    if len(sys.argv)>1:make(sys.argv[1])
    else:
        with tempfile.TemporaryDirectory() as p:
            fn=p+'/sf.tar.gz'
            subprocess.run(['curl','-fsSL','https://henke.lbl.gov/optical_constants/sf.tar.gz','-o',fn],check=True)
            make(fn)
