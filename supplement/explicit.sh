set -euo pipefail
cd "$1"
{
  printf 'import Target\nset_option pp.all true\nset_option pp.maxSteps 1000000\nset_option format.width 160\n'
  grep '^#' Audit.lean
  printf '#check StarMatchingPaw\n#print axioms StarMatchingPaw\n#print StarMatchingPaw\n'
} | lake --packages=overrides.json --no-cache --wfail env lean -j1 -DwarningAsError=true --stdin
