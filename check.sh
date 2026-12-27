#!/bin/bash
set -euo pipefail
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -IB io/rebuild.py "$1" "$2"
cd "$2"
lake_cmd=(lake --packages=overrides.json --no-cache --wfail env)
for m in Target Audit; do
  "${lake_cmd[@]}" lean -j1 -DwarningAsError=true -o ".lake/build/lib/lean/$m.olean" "$m.lean" > "$m.check"
  "${lake_cmd[@]}" leanchecker --verbose "$m" > "$m.replay" 2>&1
  grep -Fx "replaying $m" "$m.replay"
done
cmp Audit.check audit.log
printf 'import Target\nexample : StarMatchingPaw := Proof37.statement\n#check StarMatchingPaw\n#print axioms StarMatchingPaw\n#print axioms Proof37.statement\n' | "${lake_cmd[@]}" lean -j1 -DwarningAsError=true --stdin | tee target.log
