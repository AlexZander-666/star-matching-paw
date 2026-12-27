"""Offline verification from a fresh extraction, using a pinned Lean installation and cached libraries."""
import hashlib, json, os, re, runpy, shutil, subprocess, sys, time
from pathlib import Path

if not __debug__: raise RuntimeError('use normal Python without -O')
here=Path(__file__).resolve().parent
src=here.parent/'src'
require=runpy.run_path(str(here/'package_views.py'))['require']
profile=runpy.run_path(str(here/'package_views.py'))['profile']
audit=runpy.run_path(str(here/'type_check.py'))['audit']
def digest(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def input_map(path):
    return {str(f.relative_to(path)):digest(f) for f in sorted(path.rglob('*'))
            if f.is_file() and (f.suffix=='.lean' or f.name in ('lean-toolchain','lakefile.toml','lake-manifest.json'))
            and f.relative_to(path).parts[0] not in ['.lake','views','variants','cache','tmp','lakehome']}

def run(out,cmd,log,env,timeout=180):
    print('+',*cmd,flush=True)
    start=time.monotonic()
    with (out/log).open('x',encoding='utf-8') as f:
        ret=subprocess.run(cmd,cwd=out,env=env,stdout=f,stderr=subprocess.STDOUT,text=True,timeout=timeout)
    report=(out/log).read_text()
    print(log, 'exit',ret.returncode, 'seconds',format(time.monotonic()-start,'.3f'),flush=True)
    if ret.returncode: print(report[-2400:],flush=True)
    ret.check_returncode()
    return report

def main():
    if len(sys.argv)!=3: raise SystemExit('python3 -IB io/rebuild.py CACHE_PACKAGES NEW_DIRECTORY')
    packages=Path(sys.argv[1]).resolve(strict=True)
    out=Path(sys.argv[2]).resolve()
    require(out.is_relative_to(Path.cwd()) and not out.is_relative_to(src),'use a fresh local output directory')
    out.mkdir(parents=True,exist_ok=False)
    env={k:v for k,v in os.environ.items() if not k.startswith(('LEAN_','LAKE_'))}
    env.update(LEAN_NUM_THREADS='1',OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1',
               GIT_OPTIONAL_LOCKS='0',GIT_ALLOW_PROTOCOL='file',PYTHONDONTWRITEBYTECODE='1',
               LAKE_HOME=str(out/'lakehome'),TMPDIR=str(out/'tmp'),XDG_CACHE_HOME=str(out/'cache'))
    for name in ('tmp','cache','lakehome'): (out/name).mkdir()
    input_files=input_map(src)
    for name in input_files:
        f=src/name
        require(not f.is_symlink(),'source symlink')
        if f.suffix=='.lean':
            bad=re.search(r'(?m)\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by)\b|#eval',f.read_text())
            require(not bad,'untrusted source '+name)
        (out/name).parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(f,out/name)
    require(not any(out.rglob('*.olean')),'stale compiled input')
    require(input_map(out)==input_files,'source copy mismatch')
    (out/'source.json').write_text(json.dumps(input_files,sort_keys=True,indent=2)+'\n')
    version=run(out,['lean','--version'],'lean-version.log',env)
    require('version 4.33.1,' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version,
            'wrong Lean toolchain')
    print(version.strip())
    profile(src,packages,out)
    lake=['lake','--packages=overrides.json','--no-cache','--wfail']
    order=['Definitions','Padding','Pairs','Berge','Components','Blue','Obstructions','Lower',
           'Exact','Original','Contract','Calibration']
    targets=['Proof37.'+m for m in order]+['Proof37']
    require({str(f.relative_to(out)).replace('/','.')[:-5] for f in (out/'Proof37').glob('*.lean')}
            ==set(targets[:-1]),'unexpected project module list')
    for target in targets:
        run(out,lake+['build','+'+target],'build-'+target+'.log',env)
    run(out,lake+['build'],'build-complete.log',env)
    raw=run(out,lake+['env','lean','-j1','-DwarningAsError=true','Audit.lean'],'audit.log',env)
    ref=(here/'reference.txt').read_text()
    audit((out/'Audit.lean').read_text(),ref,raw)
    require(raw==ref,'nonidentical audit text')
    replay=run(out,lake+['env','leanchecker','--verbose','Proof37'],'replay.log',env,360)
    require(sorted(replay.splitlines())==sorted('replaying '+m for m in targets),'wrong replay coverage')
    print('exact module list replayed:',len(targets))
    mutants=run(out,lake+['env',sys.executable,'-IB',str(here/'mutations.py'),'.','variants'],
                'mutations.log',env,180)
    require(mutants.count('rejected as type mismatch')==7 and 'unchanged accepted' in mutants,'semantic controls')
    checks=run(out,[sys.executable,'-IB',str(here/'controls.py')],'controls.log',env)
    require(checks==(here/'controls.txt').read_text(),'different exact controls')
    require(input_map(out)==input_files and input_map(src)==input_files,'inputs changed during run')
    print('PASS: cold project build, public entry import, declared types, allowed axioms, kernel replay, controls.')
if __name__=='__main__': main()
