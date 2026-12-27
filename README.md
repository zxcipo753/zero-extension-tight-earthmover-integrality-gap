# A tight Ω(log k / log log k) integrality gap for the earthmover and metric relaxations of 0-Extension

[Qian Peng](https://orcid.org/0009-0009-2486-2485) and [Peiwei Wu](https://orcid.org/0009-0008-3096-1669)  
December 28, 2026 · Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Read the preprint](main.pdf) · [LaTeX source](main.tex) · [Finite checks](verify.py) · [Citation metadata](CITATION.cff)

## Result

For every sufficiently large number $k$ of terminals, a single instance gives a gap of $\Omega(\log k/\log\log k)$ for both LPs. The upper bound of Fakcharoenphol, Harrelson, Rao and Talwar gives the matching order.

The proof assigns all nonterminal cost to edges at the finest level of a sequence of graph lifts. For an integral labeling, a scalar variation estimate and a partition of small balls rule out intermediate spread on inexpensive edges. Stopping at the first expensive edge keeps the charges disjoint as the number of levels grows.

| Hypothesis | Lower bound for both LPs | Upper bound for both LPs |
| --- | --- | --- |
| Exactly $k$ terminals | $\Omega(\log k/\log\log k)$ | $O(\log k/\log\log k)$ |
| Cost graph excludes $K_r$ as a minor | $\Omega(\log r/\log\log r)$ | $O(\log r)$ |
| A graph realizing the terminal metric excludes $K_r$ as a minor | $\Omega(\log r/\log\log r)$ | $O(\log r)$ |

The minor-free examples satisfy both restrictions at once by vertex count. Section 9 gives a self-contained linear bound in $r$ and derives the logarithmic bound from [Conroy and Filtser, Theorem 2](https://arxiv.org/abs/2504.00278). The exact dependence on $r$ remains open.

Section 10 applies [Manokaran, Naor, Raghavendra and Schwartz, Theorem 1.3](https://doi.org/10.1145/1374376.1374379) under the Unique Games Conjecture for each sufficiently large fixed $k$. The transfer gives no minor restriction on the cost graph.

## Reproduction

Check the distributed files before rebuilding. The manifest covers the manuscript, its source, the verifier, this guide and the citation file. The metadata for Zenodo are excluded.

```sh
shasum -a 256 -c SHA256SUMS.txt
OMP_NUM_THREADS=1 python3 -IB -W error verify.py
tectonic main.tex
```

The verifier uses the Python 3 standard library and exact integer or rational arithmetic. It needs assertions enabled. Tectonic may fetch TeX packages on the first build. A fresh PDF can have a different checksum because of build metadata.

## What the script checks

| Calculation | Finite scope |
| --- | --- |
| Numerical inequalities | Rational bounds for the constants used in the proof |
| Permutation forcing | 4,992 cases on four symbols |
| Projection and transport | 1,024 ordered pairs, plus compositions of matchings |
| Greedy forest | 4,096 weighted graphs on four vertices |
| Expansion and median inequality | 1,522 marked boundaries on the complete bipartite graph $K_{3,3}$, plus ternary scalar maps |
| Scalar variation | 1,024 indicator labelings of one lift |
| Iterated transport and edge weights | Three labelings of a hierarchy with 6,912 bottom edges |
| Thresholds and tails | 1,179 intermediate-spread empirical laws |
| Stopping | 19,683 combinations of leaf values and stopping flags |

The finite examples test individual steps. The uniform existence of the lifts, the estimates for arbitrary height and the asymptotic gap follow from the proofs in Sections 2–8.
