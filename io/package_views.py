"""Expose compiled libraries from *verified* Git checkouts to Lake without writing in them."""
from hashlib import sha256
from pathlib import Path
import json, os, re, subprocess

def require(test,message):
    if not test: raise RuntimeError(message)

def git(path,*args):
    return subprocess.check_output(['git','--no-optional-locks','-C',str(path),*args],
                                   text=True).strip()

def profile(source, packages, dest):
    packages=packages.resolve(strict=True)
    lock=json.loads((source/'lake-manifest.json').read_bytes())
    entries=lock['packages']
    byname={p['name']:p for p in entries}
    require(len(byname)==len(entries)==9 and 'mathlib' in byname,'lock structure')
    ref=packages/'mathlib'
    require((ref/'lean-toolchain').read_bytes()==(source/'lean-toolchain').read_bytes(),'toolchain')
    inherited=json.loads((ref/'lake-manifest.json').read_bytes())['packages']
    require({p['name'] for p in inherited}==byname.keys()-{'mathlib'},'transitive package names')
    for p in inherited:
        for key in ('type','url','rev','subDir','configFile'):
            require(p[key]==byname[p['name']][key],f"transitive lock {p['name']}/{key}")
    overrides=[]
    for name, item in sorted(byname.items()):
        require(re.fullmatch('[A-Za-z][A-Za-z0-9_]*',name) and item['type']=='git','unsafe name')
        path=packages/name
        rev=git(path,'rev-parse','HEAD')
        require(re.fullmatch('[0-9a-f]{40}',rev) and rev==item['rev'],f'git revision {name}')
        require(not git(path,'status','--porcelain','--untracked-files=no'),f'dirty checkout {name}')
        print(name,rev,'tracked files clean',flush=True)
        lib=path/'.lake/build/lib/lean'
        require(lib.is_dir() or name=='Cli','missing dependency library '+name)
        if lib.is_dir():
            require(not (lib/'Proof37').exists() and not (lib/'Proof37.olean').exists(),
                    'local proof namespace is already present in dependencies')
        v=dest/'views'/name
        v.mkdir(parents=True,exist_ok=False)
        cfg='name = '+json.dumps(name)+'\n'
        if lib.is_dir():cfg+='leanLibDir = '+json.dumps(str(lib))+'\n'
        if name=='mathlib':
            cfg+=''.join('\n[[require]]\nname = '+json.dumps(row['name'])+'\npath = "../'+
                         row['name']+'"\n' for row in inherited)
        (v/'lakefile.toml').write_text(cfg)
        (v/'lake-manifest.json').write_text(json.dumps(dict(
          name=name,version=lock['version'],packagesDir='.lake/packages',packages=[],
          fixedToolchain=False,lakeDir='.lake'))+'\n')
        overrides.append(dict(type='path',name=name,dir=str(v.resolve()),scope='',
          manifestFile='lake-manifest.json',configFile='lakefile.toml',inherited=name!='mathlib'))
    (dest/'overrides.json').write_text(json.dumps(dict(version=lock['version'],packages=overrides),
                                                 indent=2)+'\n')
    print('Tutte.lean',sha256((ref/'Mathlib/Combinatorics/SimpleGraph/Tutte.lean').read_bytes()).hexdigest())
    print('Tutte.olean',sha256((ref/'.lake/build/lib/lean/Mathlib/Combinatorics/SimpleGraph/Tutte.olean').read_bytes()).hexdigest())

if __name__=='__main__':
    import sys
    profile(*(Path(arg) for arg in sys.argv[1:]))
