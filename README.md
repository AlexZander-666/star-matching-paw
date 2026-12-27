# A four-component proof for stars, matchings and the pendant triangle

Bowen Zuo and Xiaojuan Luo (corresponding author), East China University of Science and Technology.

For integers **t ≥ 4, m ≥ 3**, the least positive order forcing a red star with t leaves, a green matching of m edges or a blue triangle with an edge to a fourth vertex is **max(2m+t, 2t+m)**. Copies are ordinary subgraphs. Parameters may coincide and edges have distinct endpoints.

Read the [paper](paper/paper.pdf) or its [TeX source](paper/paper.tex). [Guo and Zhang](https://arxiv.org/abs/2612.29928v1) posed the problem and gave both lower colourings. A [public announcement and correction](https://github.com/the-omega-institute/trureturing/issues/46284#issuecomment-7912173379) already states this formula on a larger domain. Our contribution is a component argument and a Lean formalization. We make no priority claim. The upper bound uses one Tutte–Berge set. We first avoid a largest remaining component, then count it among the possible common neighbours.

## Proof and audit

* [Proof37.statement](src/Proof37/Contract.lean) states the minimum on unordered edges. [StarMatchingPaw](src/Target.lean) gives a second literal type assignment. No matching formula, colouring restriction or external computation is an assumption.
* [Original](src/Proof37/Original.lean) proves equivalence of colourings, [Berge](src/Proof37/Berge.lean) derives the matching identity, and [Components](src/Proof37/Components.lean) and [Blue](src/Proof37/Blue.lean) prove the upper bound. [Lower](src/Proof37/Lower.lean), [Calibration](src/Proof37/Calibration.lean) and [Exact](src/Proof37/Exact.lean) handle both examples, their extremal witnesses and minimality.
* [Build record](verification/run.json), [commands](verification/build.log), [kernel log](verification/kernel.log), [ordinary output](verification/audit.log) and [explicit types](supplement/explicit.log). The 137 ordinary type and axiom reports are compared to fixed printer output. Ordinary output can hide binder types. The explicit export also checks the target and prints its body. The main theorem is assigned to the original type in Lean. The only reported axioms are propext, Classical.choice and Quot.sound.
* The build uses precompiled dependencies at the nine Git revisions in [the lock](src/lake-manifest.json). It checks tracked files and records the Tutte source and object digests. The project was built from source and replayed module by module. The [separate fresh replay](verification/fresh.log) checks the constants reachable from Target in a fresh environment. No rebuild of Mathlib from source is claimed.

## Reproduce from the archive root

Use Lean 4.33.1 (commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6) first on PATH, Git, Bash and Python 3.11 or later. Set PACKAGES to the parent of the nine clean, compiled library checkouts matching the lock, including mathlib. Use a new output directory each time. The Linux verification used Python 3.12.3. The complete distribution includes SHA256SUMS.

~~~sh
sha256sum -c SHA256SUMS
export LEAN_NUM_THREADS=1
bash check.sh "$PACKAGES" work
bash supplement/explicit.sh work > reader.log
python3 -IB supplement/compare.py reader.log work/audit.log
(cd work && lake --packages=overrides.json --no-cache env leanchecker --fresh --verbose Target)
~~~

The tests include fourteen lower colourings, ordinary versus induced copies, mixed deletion sets, seven modified interfaces and changes to the printed audit records. These checks diagnose mistakes. The universal result follows from the Lean proof. The paper can be rebuilt with two runs of pdflatex on paper.tex from the paper directory.

Bowen Zuo provided the ideas, decisions and methods. Xiaojuan Luo supervised the research direction. AI assisted with writing code and preparing the manuscript. The original code and scripts are licensed under Apache-2.0. The paper is copyright 2026 Bowen Zuo and Xiaojuan Luo and is distributed separately from the software licence. Mathlib and the other dependencies retain their respective licences and are not bundled.
