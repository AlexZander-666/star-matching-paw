"""Compare a reader's explicit and ordinary reports; no theorem is inferred from output text."""
from pathlib import Path
import re, sys, runpy
p=Path(__file__).resolve().parent
root=p.parent
names=re.findall(r'^#check (\S+)$',(root/'src/Audit.lean').read_text(),re.M)
assert len(names)==len(set(names))==137 and __debug__
ref=(p/'explicit.log').read_bytes()
assert not re.search(r'⋯|…|\.\.\.|error:|sorryAx',ref.decode())
assert re.findall(r"^'([^']+)' (?:does not depend|depends)",ref.decode(),re.M)==names+['StarMatchingPaw']
assert b'Function.Embedding.{1, 1} (Prod.{0, 0} (Fin m) Bool) (Fin n)' in ref
if Path(sys.argv[1]).read_bytes()!=ref: raise ValueError('explicit output changed')
check=runpy.run_path(str(root/'io/type_check.py'))['parse']
orig=(root/'io/reference.txt').read_text()
assert check(orig,names)==check(Path(sys.argv[2]).read_text(),names)
def compare(text):
    if check(text,names)!=check(orig,names): raise ValueError('ordinary report changed')
compare(orig)
for name in ['Proof37.Painting.graph','Proof37.witness_large','Proof37.statement']:
    start=orig.index(name)
    end=orig.index("\n'"+name+"'",start)
    row=orig[start:end]
    assert ' : ' in row
    bad=orig[:start]+row.replace(' : ',' : Unit → ',1)+orig[end:]
    assert check(bad,names)!=check(orig,names)
    try: compare(bad)
    except ValueError: print('rejected type-only edit',name)
    else: raise RuntimeError('accepted type-only edit')
print('MATCH explicit 137 + StarMatchingPaw, ordinary 137; 3 report edits rejected')
