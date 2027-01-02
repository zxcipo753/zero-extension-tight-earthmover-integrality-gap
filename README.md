# A tight Ω(log k / log log k) integrality gap for the earthmover and metric relaxations of 0-Extension

[Qian Peng](https://orcid.org/0009-0009-2486-2485) and Peiwei Wu

[Qian Peng](mailto:qianpeng@student.unimelb.edu.au) is the sole corresponding author and responsible maintainer.

[Paper and Lean companion, v1.1.2](https://doi.org/10.5281/zenodo.25830184) · [Version history](https://doi.org/10.5281/zenodo.25696550) · [Source repository](https://github.com/zxcipo753/zero-extension-tight-earthmover-integrality-gap)

In 0-Extension, each vertex of a weighted graph receives a terminal label and each terminal must label itself. How much can one save by allowing fractional assignments or extending the terminal metric? For every sufficiently large terminal count $k$, a single instance has integral optimum at least $c\,g(k)$ times each relaxation optimum, where $c>0$ is absolute and $g(k)=\log_2 k/\log_2(\log_2 k)$. This matches the general rounding order.

The two rates depend differently on the terminal aspect ratio. The table gives the worst ratios for exactly $k\ge 4$ terminals and aspect ratio at most $R$, for every real $R\ge 1$.

| Ratio | Order of the supremum |
| --- | --- |
| Integral / earthmover | $\Theta(\min\{g(k),\sqrt R\})$ |
| Integral / metric | $\Theta(\min\{g(k),R\})$ |

For each pair $(k,R)$ one instance witnesses both lower bounds up to absolute constants. For researchers studying approximation algorithms and metric embeddings, this identifies when the stronger LP helps. For example, at $R=g(k)$ the metric gap can already reach order $g(k)$ while the earthmover gap is at most of order $\sqrt{g(k)}$. Both LP results are unconditional.

## The objectives

[Problem](Gap/Weighted.lean) allows arbitrary finite graphs with nonnegative real weights, including loops, parallel edges, isolated vertices and terminal pairs. The nonempty terminal set $T$ carries a metric $D$. The objective sums the edge weights times the corresponding distances.

* An integral map fixes every terminal and uses the distance between endpoint labels.
* An earthmover assignment gives each vertex one probability law on $T$, shared by all incident edges. Terminals get point masses. The edge distance is the infimum of expected distance over its own couplings of the two laws. Testing both marginals against all functions includes testing every singleton indicator.
* The metric LP pays the distance in one pseudometric on all vertices extending $D$. Off-diagonal zeros are allowed outside terminal pairs.

Write $I,E,P$ for the respective objective infima. Each supremum ranges over instances where the denominator of that ratio is positive. Aspect at most $R$ means that for some $r>0$ all distinct terminal distances lie in $[r,rR]$. The lower construction uses probability laws on nonterminal pairs and on attachments to terminals, scaling the attachment weights by $1/L$. [Instance.optima](Gap/Weighted.lean#L137) identifies all three values with those of the corresponding weighted graph.

## What the eight comparisons say

The [Challenge](GapChallenge.lean) states the results in [Comparator order](comparator.json). The links below go to the proofs.

**1. [Gap.gap](Gap/GapTheorem.lean#L90) · Theorem 1.** One positive constant and one threshold work for both conclusions. For every large enough integer $k$ there is an instance with exactly $k$ terminals. Separately, for every large enough forbidden order $r$ there is an instance excluding $K_r$ in both its positive-weight support and a shortest-path realization of the terminal metric on the terminals themselves. The second witness has no prescribed terminal count. Both ratios are at least $c\,g(k)$ in the first case and $c\,g(r)$ in the second, with both denominators positive. A minor requires disjoint nonempty connected branch sets with pairwise adjacency. The proof uses vertex counts and the complete graph weighted by $D$ for the realization.

**2. [Gap.aspect](Gap/Aspect.lean#L84) · Theorem 8.** Two absolute positive constants bound both suprema in the table from below and above, uniformly in $k,R$. The joint witness has exactly $k$ terminals, aspect at most $R$ and both denominators positive. It need not maximize either ratio. For bounded $\min\{g(k),R\}$ a discrete metric and a unit edge between distinct terminals give $I=E=P=1$.

**3. [Gap.Base.uniformLift](Gap/GapTheorem.lean#L72) · Lemma 2.** Set $N=2^\ell$ with $\ell\ge 10{,}000$. The loopless base has finitely many indexed edges, degree at most 200, and pairwise edge-disjoint designated bundles of 100 parallel edges oriented consistently within each bundle. The vertex type need not be finite. For any fiber of size $N$, one choice of a permutation per edge produces a simple lift meeting both tests simultaneously. Every finite set $U$ of size at least two with occupancy $u^{10}\le N^9$ in each fiber spans at most $(1+4096/\ell)(|U|-1)$ edges. In each designated bundle every set of $m\le N$ vertices across its two fibers has at least $m$ crossing edges.

**4. [Gap.Network.sets](Gap/AllScales.lean#L157) · Lemma 3.** Take integer width $w\ge4$, $\ell\ge1{,}310{,}720{,}000{,}000$ and any [history](Gap/AllScales.lean#L15) of $n$ lift steps from the expanding, locally sparse top bundle. Each step subdivides every edge into $w$ segments, keeps the two end segments single, makes 100 copies of each internal segment and lifts. The history records capped sparsity, internal expansion and shortest paths. For each $j<n$ put $s=w^j\ell$. Every subset of at most $2N$ vertices, including the empty set, admits a random partition of diameter at most $4010s$ with pair separation probability at most $40960D(x,y)/s$ in the graph metric. Here $j=i-1$ in the paper. At $n=0$ there is no scale to test.

### Laws on the hierarchy

For the remaining statements fix a [geometry](Gap/Construction.lean#L93) with $L=\ell\ge q$, $a=1/40960000000$ and $q=100\cdot4013\cdot40960000000$. Its data include the terminal fibers, projections, one-level partitions and expanding top bundle. The library [constructs geometries](Gap/GapTheorem.lean#L85) and [histories](Gap/AllScales.lean#L46). Neither main theorem assumes their existence.

Take the least integer $h\ge0$ with $q^h\ge L$. At depth $0\le n\le h$ the scale is $s=q^n L$, so the paper's top index is $h+1$. Spread $F(\mu)$ is the minimum expected distance from a sample of $\mu$ to a terminal center.

**5. [Gap.Geometry.bundleBound](Gap/Applications.lean#L19) · Lemma 4.** On any expanding bundle of 100 matchings give each of its $2N$ vertices an arbitrary terminal law. If mean earthmover cost over matching edges is at most $as/100$ and the uniform mixture has spread strictly above $4011s$, fewer than $N$ vertex laws have spread at most $4as$.

For the final three comparisons take any integral labeling of the bottom nonterminals and any $0<b\le a/(100q)$. In a [chain](Gap/Chain.lean) the label law at a vertex averages over its corner descendants. The edge law is the half-sum of the endpoint laws. A separate experiment follows child edges down to a bottom pair. Write $A_e$ for the expected terminal distance of its labels divided by $L$. In Lean the edge cost at scale $s$ is $sA_e$.

**6. [Gap.Geometry.edgeBounds](Gap/Applications.lean#L35) · Lemmas 5 and 6.** On every chain edge, draw two independent labels from the edge law. For every real test function their expected absolute difference in test values is at most $4s/L$ times the expected absolute difference on the labeled bottom pair. This holds at every cost. If $A_e\le b$, spread is strictly below $as$ or strictly above $4as$.

**7. [Gap.Geometry.ordinaryStop](Gap/Applications.lean#L56) · Lemma 7, ordinary parent.** Take any division into $q$ segments above the chain, with matching permutations and expanding internal bundles. Consider a parent edge of cost at most $bqs$ and spread at least $aqs$. Sample a uniform segment, then a uniform matching index and row. In the construction the single end matching repeats across the indices. The probability of child spread below $as$ is at most 100 times the probability of child cost strictly above $bs$.

**8. [Gap.Geometry.rootStop](Gap/Applications.lean#L79) · Lemma 7, root.** At $n=h$, use the uniform mixture of top vertex laws with spread at least $aqs$. Assume the single top bundle has average cost at most $bs$. A uniform matching index and row give the same probability bound. In both cases a child at cost $bs$ is inexpensive and spread exactly $as$ counts as diffuse.

## Relation to earlier work

[Călinescu, Karloff and Rabani](https://doi.org/10.1137/S0097539701395978) gave a metric gap of order at least $\sqrt{\log k}$. [Schwartz and Tur](https://doi.org/10.1145/3406325.3451071) raised the metric lower bound to $\Omega((\log k)^{2/3})$ using expander extensions. Section 1 of v1.1.2 also mentions Konstantin Makarychev's catalogued STOC 2027 submission on a metric gap of order $\Omega(\log k/(\log\log k)^5)$ via randomized lifts of growing depth as background context. Since $P\le E\le I$, a metric gap alone need not give an earthmover gap.

[Karloff, Khot, Mehta and Rabani](https://doi.org/10.1137/070685671) obtained an $\Omega(\sqrt{\log k})$ earthmover gap for 0-Extension. Their $\Omega(\log k)$ result concerns general metric labeling. [Chen and Zhu, Theorem 1](https://arxiv.org/abs/2611.33928v1) give $\Omega_\varepsilon((\log k)^{1-\varepsilon})$ for each fixed $0<\varepsilon<1$ and arbitrarily large $k$. Their tower has fixed height $t$, exponent $(t-1)/(t+1)$ and height-dependent constants. Here the height grows. The proof adapts the partition and cloud ideas. It places nonterminal costs only on the finest edges and charges loss of spread at the first expensive edge, avoiding a factor proportional to height.

Theorem 8 uses two known rounding bounds. [Round.general](Gap/General.lean#L137) reproves the [Fakcharoenphol–Harrelson–Rao–Talwar](https://dblp.org/rec/conf/soda/FakcharoenpholHRT03) metric bound by scale averaging with finite probability laws. The interval, band and radius arguments reuse code from Peng and Wu’s [genus and vertex-deletion development](https://github.com/zxcipo753/zero-extension-euler-genus-deletion-gaps). [Proposal.earthRound](Gap/EarthRound.lean#L94) gives a direct proof of the Karloff et al. square-root bound. It adapts [Kleinberg–Tardos](https://doi.org/10.1145/585265.585268) shared proposals through finite minimization and mixing. These proofs establish cost bounds. No running-time result or claim of novelty or priority is implied.

## Scope, provenance and checks

The selection covers Theorems 1 and 8 and Lemmas 2–7 in §§1–8 and §10. The library includes the general comparison from §9.4. The separate $O(r)$ and $O(\log r)$ excluded-minor upper bounds of §9, including the [Conroy–Filtser](https://arxiv.org/abs/2504.00278v1) application, and §11's conditional hardness transfer under the Unique Games Conjecture via [Manokaran et al.](https://doi.org/10.1145/1374376.1374379) are outside scope. The selection omits general LP attainment, the full two-sided cost interpolation, unnumbered corollaries including the joint minor and aspect constraints, and finite computational examples. Lean uses the total surcharge on a distinct pair, twice the paper's leaf length.

The [v1.1.0 manuscript](https://doi.org/10.5281/zenodo.25704518) and [v1.1.1 manuscript](https://doi.org/10.5281/zenodo.25711445) share the same numbered statements. The earlier v1.1.0 proof library assumed a geometric family. This package builds on the expanded proof modules distributed in [v1.1.2](https://doi.org/10.5281/zenodo.25830184) (matching v1.1.1 on all `Gap/*.lean` sources). Of its 65 modules under `Gap/`, 59 are byte-identical here. Comparator adjustments change imports and proof terms in `Law`, support symmetry in `Graphs` and an index proof in `Subdivision`. In `Graphs`, `Origin`, `AllScales` and `Applications`, explicit casts of natural numerals to reals preserve the constants. The umbrella module, toolchain and manifest match v1.1.2.

[GapSolution](GapSolution.lean) re-exports [Gap](Gap.lean). These are the two default targets. The standalone Challenge imports only Mathlib and leaves eight theorem proofs open. It has 330 lines and 27,968 bytes. Keeping the geometry and sampling definitions visible takes the file above the preferred 300 lines. It stays within the 1,000-line and 100 KiB limits. Lean 4.35.0 and Mathlib are pinned. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.

The supplied warm and cold Colab transcripts for the comparison attributed to `ae45475e335cff5349baedb02043ea20fa19cb87` report successful builds and Comparator exit 0 for all eight targets. Both con-ron and con-leche report 28,939 declarations with `--verified`. Lean's default kernel also accepts. The logs omit the commit hash and report a disabled sandbox and a Mathlib URL warning. This is preflight evidence only. Codex separately audited the statements, source correspondence and metadata statically. No Palomar verification, registration or human peer review is claimed.

Qian Peng and Peiwei Wu developed the research program and proof strategy. They credit Antigravity and Codex for proof exploration, verification scripts, Lean formalization and manuscript drafting. Codex also prepared and reviewed this package. The [MIT license](LICENSE) covers this repository snapshot. The Zenodo deposit retains [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
