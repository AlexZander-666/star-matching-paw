"""Parse complete Lean output, binding every type to one allowlisted axiom report."""
import re

def require(test,reason):
    if not test: raise ValueError(reason)

def parse(text, names):
    require(len(names)==len(set(names))>0,'empty/duplicated request')
    # No gaps: the entire file must consist of the expected records in the expected order.
    ax=re.compile(r"^'([^'\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\[\]]*)\])\n",re.M)
    cur=0
    reports=[]
    for name in names:
        end=ax.search(text,cur)
        require(end and end[1]==name,'unexpected/missing axioms for '+name)
        typ=text[cur:end.start()]
        require(re.match(re.escape(name)+r'(?:\.\{| |\n)',typ),'wrong type heading '+name)
        require(' : ' in ' '.join(typ.split()),'missing type '+name)
        require(all(ln.startswith(' ') for ln in typ.splitlines()[1:]),'unexpected data '+name)
        args=tuple(x.strip() for x in end[2].split(',')) if end[2] is not None else ()
        require(len(args)==len(set(args)) and set(args)<={'propext','Classical.choice','Quot.sound'},
                'bad axioms for '+name)
        reports.append((name,typ,args))
        cur=end.end()
    require(cur==len(text),'extra output, duplicate or truncated record')
    return reports

def audit(source, reference, text):
    names=re.findall(r'^#check (\S+)$',source,re.M)
    require(names==re.findall(r'^#print axioms (\S+)$',source,re.M),'malformed audit driver')
    require(len(names)==137 and {'Proof37.statement','Proof37.tutte_berge','Proof37.Original.ramsey',
        'Proof37.Calibration.second_large','Proof37.exact_ramsey'}<=set(names),'missing targets')
    expected=parse(reference,names)
    def check(log):
        observed=parse(log,names)
        require(observed==expected,'type or dependency list changed')
    check(text)
    wrapped=text.replace('Classical.choice, Quot.sound]', 'Classical.choice,\n Quot.sound]',1)
    require(wrapped!=text,'no wrapping exercise')
    check(wrapped)
    tests={
        'forbidden on continuation':wrapped.replace('\n Quot.sound]', '\n sorryAx]',1),
        'missing closing bracket':wrapped.replace('\n Quot.sound]', '\n Quot.sound',1),
        'altered main type':text.replace('Proof37.statement (t m : ℕ) (ht : 4 ≤ t)',
                                        'Proof37.statement (t m : ℕ) (ht : 5 ≤ t)',1),
        'altered auxiliary type':text.replace('¬M.IsPerfectMatching','M.IsPerfectMatching',1),
        'missing type':text[len(expected[0][1]):],
        'duplicate':text+text,
        'truncated':text[:-21],
        'dropped axiom':text.replace('propext, Classical.choice, Quot.sound','propext, Quot.sound',1)
    }
    for label,bad in tests.items():
        require(bad!=text and bad!=wrapped, 'mutant was a no-op '+label)
        try: check(bad)
        except ValueError: print('audit mutation rejected:',label)
        else: raise RuntimeError('accepted malformed output '+label)
    print('exact types and dependencies checked:',len(expected))
    print('used baseline:',sorted({a for _,_,axs in expected for a in axs}))
    return expected
