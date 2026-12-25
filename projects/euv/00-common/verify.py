"""Replay all small screens, run the hybrid package, and check the project index.
Run with the pinned Python dependencies. All calculations use a temporary copy.
"""
from pathlib import Path
import csv, os, sys, subprocess, re, shutil, tempfile, math, hashlib
sys.dont_write_bytecode=True
from budget_checks import check_budgets
from conversion_checks import check_conversions
from euv import deliver,gaussian_band,coupling,photon,e
ROOT=Path(__file__).resolve().parents[1]

def check_table(src,out):
    with src.open() as a,out.open() as b:
        tab1,tab2=list(csv.reader(a)),list(csv.reader(b))
    assert len(tab1)>1 and len(tab1)==len(tab2) and tab1[0]==tab2[0],src
    for i,(l,r) in enumerate(zip(tab1,tab2)):
        assert len(l)==len(r)==len(tab1[0]),(src,i)
        for x,y in zip(l,r):
            if x==y: continue
            assert math.isclose(float(x),float(y),rel_tol=1e-9,abs_tol=1.e-25),(src,i,x,y)
def check_lean(log, source):
    assert not re.search('warning:|error:|sorryAx',log),log
    lines=re.findall(r'depends on axioms: \[([^\]]*)\]',log)
    code=source.read_text()
    names=re.findall(r'^(?:private )?theorem (\w+)',code,re.M)
    prints=re.findall(r'^#print axioms (?:\w+\.)*(\w+)',code,re.M)
    assert names and sorted(prints)==sorted(names) and len(lines)==len(names),source
    for line in lines:
        assert {name.strip() for name in line.split(',')} <= {'propext','Quot.sound','Classical.choice'},line

    return len(lines)

def main():
    if not __debug__: raise RuntimeError('Enable Python assertions')
    assert 91.84<photon/e<91.85 and deliver(1000,1,.5)==500
    assert gaussian_band(13.5,.27)>.76 and gaussian_band(13.2,.001)<1.e-8
    assert coupling(0)==1 and .79<coupling(2.15)<.8
    for arg in [-.1,1.001]:
        try: deliver(1,arg,.5)
        except ValueError: continue
        raise ValueError('Invalid acceptance passed')
    with (ROOT/'summary.csv').open() as f: summary=list(csv.DictReader(f))
    assert [r['id'] for r in summary]==[f'{i:02}' for i in range(1,28)]
    index=(ROOT/'README.md').read_text()
    assert {r['directory'] for r in summary}=={d.name for d in ROOT.glob('[0-9][0-9]-*') if d.is_dir() and d.name!='00-common'}
    assert 'Queued' not in index and '27 studies reviewed' in index
    rows=['| {id} | [{route}]({directory}/README.md) | {evidence} | {decision} | {finding} |'.format(**r) for r in summary]
    assert rows==re.findall(r'^\| \d+ \|.*$',index,re.M)
    for r in summary:
        doc=(ROOT/r['directory']/'README.md').read_text()
        assert doc.startswith('# '+r['id']+' · ') and '[All 27 studies](../README.md)' in doc
    print('Catalog, directories, and evidence rows',len(summary))
    for doc in ROOT.rglob('*.md'):
        for link in re.findall(r'\]\(([^)]+)\)',doc.read_text()):
            if '://' not in link:assert (doc.parent/link.split('#')[0]).exists(),(doc,link)
    common=ROOT/'00-common'
    assert (common/'lean-toolchain').read_bytes()==(ROOT.parent.parent/'lean-toolchain').read_bytes()
    with tempfile.TemporaryDirectory() as t:
        tmp=Path(t)/'euv'
        shutil.copytree(ROOT,tmp,symlinks=True,ignore=shutil.ignore_patterns('*.zip','__pycache__'))
        shutil.copy(common/'lean-toolchain',tmp/'lean-toolchain')
        counted=0
        tables=0
        for r in summary:
            name=r['directory']
            folder=tmp/name
            assert name+'/README.md' in index and name.startswith(r['id']+'-')
            for table in folder.glob('*.csv'):table.unlink()
            if r['id']=='20':
                subprocess.run(['sh','run.sh'],cwd=folder,env=dict(os.environ,PYTHON=sys.executable),check=True,stdout=subprocess.DEVNULL)
                counted+=check_lean((folder/'verify.log').read_text(),folder/'Bounds.lean')
                for line in (ROOT/name/'SHA256SUMS').read_text().splitlines():
                    digest,source=line.split()
                    assert hashlib.sha256((ROOT/name/source).read_bytes()).hexdigest()==digest,source
            else:
                for src in sorted(folder.glob('*.py')):
                    # The instrument CLI uses real input files. validate.py exercises it.
                    task=[sys.executable,'-B',src.name]
                    if src.name=='measure.py':
                        task.append('--help')
                    subprocess.run(task,cwd=folder,check=True,
                                   stdout=None if src.name=='validate.py' else subprocess.DEVNULL)
                run=subprocess.run(['lean','-DwarningAsError=true','Check.lean'],cwd=folder,text=True,stdout=subprocess.PIPE)
                if run.returncode:
                    print(name,run.stdout,flush=True)
                    run.check_returncode()
                counted+=check_lean(run.stdout,folder/'Check.lean')
            originals={p.name for p in (ROOT/name).glob('*.csv')}
            assert originals and originals=={p.name for p in folder.glob('*.csv')},name
            tables+=len(originals)
            for table in originals:check_table(ROOT/name/table,folder/table)
            print(name,'OK',flush=True)
        print("Lean declarations",counted,"regenerated CSV tables",tables)
        check_budgets(tmp)
        check_conversions(tmp)
        with (tmp/'03-inverse-compton-scattering/results.csv').open() as f:
            ref={(float(r['pump_nm']),float(r['waist_um']),float(r['electron_rms_um'])):float(r['source_W']) for r in csv.DictReader(f)}
        with (tmp/'20-hybrid-electron-laser/screen.csv').open() as f:
            n=0
            for r in csv.DictReader(f):
                k=tuple(float(r[x]) for x in ['laser_nm','waist_um','e_rms_um'])
                if k in ref:
                    assert abs(float(r['inc_W'])/ref[k]-1)<.001
                    n+=1
            assert n==32
            print('Cross-model monochromatic and finite-width comparisons',n)
if __name__=='__main__':main()
