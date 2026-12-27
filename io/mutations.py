"""Alternate statements must fail to receive the frozen proof. Run in a fresh test folder."""
from pathlib import Path
import os, subprocess, sys

base=Path(sys.argv[1])
out=Path(sys.argv[2])
out.mkdir(exist_ok=False)
source=(base/'Proof37/Contract.lean').read_text(encoding='utf-8')
tests = [
    ('unchanged','',''),
    ('wrong_threshold','max (2 * m + t) (2 * t + m)','max (2 * m + t) (2 * t + m + 1)'),
    ('wrong_star','Fin t ↪ Fin N','Fin (t + 1) ↪ Fin N'),
    ('overlapping_pairs','(Fin m × Bool) ↪ Fin N','(Fin m × Bool) → Fin N'),
    ('missing_pendant',' ∧ edge blue x w',''),
    ('induced_only','edge blue x w','edge blue x w ∧ ¬edge blue y w ∧ ¬edge blue z w'),
    ('reused_vertex','y ≠ w ∧ z ≠ w ∧','y ≠ w ∧'),
    ('lost_diagonal','(ht : 4 ≤ t) (hm : 3 ≤ m)','(ht : 4 ≤ t) (hm : 3 ≤ m) (hd : t ≠ m)'),
]
if not __debug__:
    raise RuntimeError('rerun without optimization')
for label,old,new in tests:
    if old:
        assert source.count(old)==1, (label,old)
    data=source.replace(old,new) if old else source
    if label=='lost_diagonal':
        # The old proof still proves the weaker statement. Enforce the original type at a caller.
        data += '''\nexample (t m : ℕ) (ht : 4 ≤ t) (hm : 3 ≤ m) :
    IsLeast {N : ℕ | 0 < N ∧ ∀ c : Proof37.Original.Edges (Fin N) → Proof37.Colour,
        Proof37.Original.Wins c t m} (max (2 * m + t) (2 * t + m)) :=
  Proof37.statement t m ht hm\n'''
    path=out/(label+'.lean')
    path.write_text(data)
    proc=subprocess.run(['lean','-j1',str(path)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                        text=True,timeout=90)
    log=proc.stdout
    (out/(label+'.log')).write_text(log)
    if label=='unchanged':
        assert proc.returncode==0 and not log,(label,log)
    else:
        assert proc.returncode!=0 and ('Type mismatch' in log or 'type mismatch' in log),(label,log)
        assert not any(x in log for x in ('unknown module','unexpected token','unknown identifier',
                                            'failed to synthesize','has not been built')),log
    print(label, 'accepted' if proc.returncode==0 else 'rejected as type mismatch',flush=True)
