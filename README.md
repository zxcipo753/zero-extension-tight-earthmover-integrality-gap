# A tight Ω(log k / log log k) integrality gap for the earthmover and metric relaxations of 0-Extension

[Qian Peng](https://orcid.org/0009-0009-2486-2485) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669)  
December 28, 2026 · Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Manuscript](main.pdf) · [LaTeX source](main.tex) · [Finite checks](verify.py) · [Lean 4 companion](zero-extension-lean4.tar.gz) · [Citation](CITATION.cff)

The [published baseline](https://doi.org/10.5281/zenodo.25697969) contains the unrestricted gap theorem. The manuscript here also determines the dependence on terminal aspect ratio and tightens the stopping estimate. The link identifies the earlier deposit.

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

## Formal scope

The Lean 4 archive proves scalar variation on finite trees and derives the comparison of the LPs given a family of geometric models. The construction of the family, including uniform lift counts and the local partitions, remains outside the formalization. The formal proof uses the earlier fixed expense threshold and a weaker stopping constant. The sharper estimate, the joint aspect-ratio theorem, the full upper bounds and the hardness application are analytic.

Extract the archive into an empty directory. See its SCOPE.md for the precise hypotheses and its README.md for the distinction between the recorded kernel checks and the current manuscript binding.
