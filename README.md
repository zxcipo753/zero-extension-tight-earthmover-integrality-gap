# A tight Ω(log k / log log k) integrality gap for the earthmover and metric relaxations of 0-Extension

[Qian Peng](https://orcid.org/0009-0009-2486-2485) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669)  
December 28, 2026 · Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Manuscript](main.pdf) · [LaTeX source](main.tex) · [Finite checks](verify.py) · [Lean 4 companion](zero-extension-lean4.tar.gz) · [Citation](CITATION.cff)

The [version history](https://doi.org/10.5281/zenodo.25696550) includes the [original gap theorem](https://doi.org/10.5281/zenodo.25697969) and the [aspect-ratio theorem](https://doi.org/10.5281/zenodo.25704518). Version 1.1.1 expands the Lean 4 proofs. Version 1.1.2 (preserving the original first-release date December 28, 2026) refines the exposition and proof structure (tightening the inductive scalar estimate via path lifting and cut-mass variance) while keeping all eight numbered statements byte-identical and refreshing the manuscript digest in `zero-extension-lean4.tar.gz` without altering any Lean source or kernel export.

## Results

Let $I$ be the integral optimum, $E$ the earthmover LP optimum and $P$ the metric LP optimum. Write $g(k)=\log k/\log\log k$ for $k\ge 4$. The aspect ratio is the largest terminal distance divided by the smallest nonzero one.

| Instance class | Worst-case $I/E$ | Worst-case $I/P$ |
| --- | --- | --- |
| Exactly $k$ terminals | $\Theta(g(k))$ | $\Theta(g(k))$ |
| Exactly $k$ terminals and aspect ratio at most $R\ge1$ | $\Theta(\min\{g(k),\sqrt R\})$ | $\Theta(\min\{g(k),R\})$ |

A single instance realizes both lower bounds up to constants for each pair of budgets. The proof puts nonterminal costs on the finest edges of a hierarchy of graph lifts. A scalar variation estimate and partitions of small balls exclude intermediate spread on cheap edges. The first expensive edge on a path pays for loss of spread without a factor for the height.

Section 10 keeps the cost graph fixed and lengthens the terminal distances. The integral optimum stays of order $L$, the metric optimum stays of order one, and the earthmover optimum grows as $\sqrt{1+h}$ when a length $h\in[0,L]$ is added at each terminal. An intermediate level controls transport between the resulting distributions.

If both the cost graph and a graph realizing the terminal metric exclude $K_r$, both gaps are at least of order $\log r/\log\log r$ by vertex count. Section 9 proves an $O(r)$ bound under either restriction and uses [Conroy and Filtser](https://arxiv.org/html/2504.00278v1#S6) for $O(\log r)$. The dependence on $r$ is unresolved in general. With both exclusions and $k\ge r$ for large $r$, Section 10 recovers matching order $\sqrt R$ for $I/E$ when $R\le g(r)^2$, and order $R$ for $I/P$ when $R\le g(r)$. The hardness application in Section 11 assumes the Unique Games Conjecture and uses [Manokaran et al.](https://doi.org/10.1145/1374376.1374379) for each fixed terminal metric.

## Reproduction

Check the distributed files before rebuilding. The manifest covers the manuscript, its source, both companions, this guide and the citation file. The service metadata are kept separately.

~~~sh
shasum -a 256 -c SHA256SUMS.txt
python3 -IB -W error verify.py
tectonic main.tex
~~~

The Python verifier uses exact arithmetic and the standard library. It checks numerical inequalities, permutation forcing, forest selection, expansion, small lifts, tails and stopping. For the aspect-ratio argument it enumerates leaf extensions of finite pseudometrics, first-acceptance events and matchings between descendant laws. These tests do not prove the asymptotic statements. PDF build metadata may change the checksum on recompilation.

## Formalization

The Lean 4 companion proves Theorems 1 and 8 and Lemmas 2–7. It constructs the lifts and partitions, proves the stopping inequality with factor 100, and gives both aspect-ratio bounds with a common lower-bound instance. The separate upper bounds for excluded minors, the full cost interpolation formula and the conditional hardness argument remain outside this scope.

Extract `zero-extension-lean4.tar.gz` in an empty directory. The archive's `SCOPE.md` maps the results to their declarations. Its `README.md` explains the recorded checks and how to reproduce them.
