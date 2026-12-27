"""Exact finite checks for the accompanying paper. No files, network, randomness or packages.

Run with OMP_NUM_THREADS=1 python3 -IB -W error verify.py.
The small lifts test identities. They are not the asymptotic gap examples.
"""
from collections import Counter, deque
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import factorial

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def mean(values):
    values = tuple(values)
    assert values
    return sum(values, Q(0)) / len(values)


def constants():
    d, cap, C, H = 100, 200, 4096, 1000
    K, M = 2*C + 32768, 4*H + 10
    a = Q(1, 10**4*d*K)
    q = 100*(M+3)/a
    assert q.denominator == 1
    q = int(q)
    B = a/(10**6*d*q*K)
    # Rational majorants for the exponential and binomial estimates.
    # e^2.03 < 3^3, e^.099 < 3.
    assert 3**3*300*Q(103, 100)**99*3 < 2**26
    assert Q(101, 99) < Q(103, 100)
    assert 99 - Q(203, 100) - 26 >= 70
    assert 8*cap < 2**(C//40)
    assert Q(101, 100)**100 > 2
    assert 4*d + 2 <= H
    assert cap <= 2**8 and Q(8, 2048) < Q(1, 100)
    assert Q(26, 100)+Q(32, 2048) < Q(3, 10)
    assert 8*64*a < Q(9, 10) and 8 < 16
    assert 1 <= C and 2048+C+1 < K
    assert H+2+Q(H+2*q, q-1) <= M
    assert Q(H+2, q-1) < a/8
    assert 11*a*K*d < 1 and 5*a + 11*d*a/2 < 1
    assert 2+Q(2*(d+16), q) <= 4
    assert q*B <= a/d and q*(a-B) > M+1
    assert (256*K+16)*B + a/4 < a
    assert B/2 < a < Q(1, 128)
    assert 6*d+1 < 48*d and B/(48*d) < Q(q, 128)
    assert 8*Q(1, 3)-1 > 1
    print("PASS  rational constant bounds, q =", q)


def permutations_check():
    # Force a list of prescriptions by swaps, checking uniformity and
    # preservation of every edge disjoint from the prescribed vertices.
    n = 4
    count = 0
    for length in range(1, n+1):
        for rows in combinations(range(n), length):
            for cols in permutations(range(n), length):
                law = Counter()
                for original in permutations(range(n)):
                    new = list(original)
                    for x, y in zip(rows, cols):
                        j = new.index(y)
                        new[x], new[j] = new[j], new[x]
                    assert all(new[x] == y for x, y in zip(rows, cols))
                    assert all(new[x] == y for x, y in enumerate(original)
                               if x not in rows and y not in cols)
                    law[tuple(new)] += 1
                    count += 1
                assert len(law) == factorial(n-length)
                assert set(law.values()) == {factorial(n)//factorial(n-length)}
    print("PASS  forced-permutation cases =", count)


def graph_dist(vertices, edges):
    adj = {x: [] for x in vertices}
    for x, y in edges:
        adj[x].append(y)
        adj[y].append(x)
    result = {}
    for x in vertices:
        dist = {x: 0}
        queue = deque([x])
        while queue:
            v = queue.popleft()
            for u in adj[v]:
                if u not in dist:
                    dist[u] = dist[v] + 1
                    queue.append(u)
        assert len(dist) == len(vertices)
        result[x] = dist
    return result


def lift(vertices, edges, q=4):
    # Size-two fibers, with two disjoint matchings on each inner segment.
    fibers = {v: (2*v, 2*v+1) for v in vertices}
    position = {x: (v, v, 0) for v in vertices for x in fibers[v]}
    children = {}
    first = 2*len(vertices)
    for h, edge in enumerate(edges):
        u, v = edge
        path = [fibers[u]]
        for j in range(1, q):
            path.append((first, first+1))
            for x in path[-1]:
                position[x] = (u, v, j)
            first += 2
        path.append(fibers[v])
        segments = []
        for j, (left, right) in enumerate(zip(path, path[1:])):
            shifts = (0, 1) if 0 < j < q-1 else ((h+j) % 2,)
            bundle = tuple((left[k], right[k ^ shift])
                           for shift in shifts for k in range(2))
            for side in (0, 1):
                assert set(Counter(e[side] for e in bundle).values()) == {len(shifts)}
            segments.append(bundle)
        children[edge] = segments
    fine = [e for path in children.values() for step in path for e in step]
    assert len(set(fine)) == len(fine)
    return list(range(first)), fine, fibers, children, position


def projections():
    vertices = list(range(4))
    edges = [(0, 1), (1, 2), (2, 3), (3, 0)]
    old = graph_dist(vertices, edges)
    q = 4
    pts, fine, fibers, paths, pos = lift(vertices, edges, q)
    dist = graph_dist(pts, fine)
    # The global discrete threshold has the same per-edge law as in the proof.
    rounded = [{x: (v if j > u else w) for x, (w, v, j) in pos.items()}
               for u in range(q)]
    for x in pts:
        for y in pts:
            values = [old[draw[x]][draw[y]] for draw in rounded]
            assert sum(values) <= dist[x][y]
            assert dist[x][y] <= q*min(values)+4+2*q
            assert max(values)*q <= dist[x][y] + 2*q
    for u in vertices:
        for v in vertices:
            for x, y in product(fibers[u], fibers[v]):
                assert q*old[u][v] <= dist[x][y] <= q*old[u][v]+4
    for (u, v), path in paths.items():
        # All choices of matchings give couplings of the two uniform laws.
        for index in product(*(range(len(step)//2) for step in path)):
            reached = list(fibers[u])
            for step, pick in zip(path, index):
                matching = dict(step[2*pick:2*pick+2])
                reached = [matching[x] for x in reached]
            assert set(reached) == set(fibers[v])
            assert all(dist[x][y] == q for x, y in zip(fibers[u], reached))
    print("PASS  projected distances and lift couplings, ordered pairs =", len(pts)**2)


def bundle_checks():
    # K_{3,3} and all subsets, scalar maps, and binary edge markings.
    edges = list(product(range(3), range(3, 6)))
    for x in product(range(3), repeat=6):
        med = sorted(x)[2]
        assert sum(abs(y-med) for y in x) <= sum(abs(x[u]-x[v]) for u,v in edges)
    tested = 0
    for x in product((0, 1), repeat=6):
        if sum(x) > 3:
            continue
        boundary = {i for i, (u,v) in enumerate(edges) if x[u] != x[v]}
        assert len(boundary) >= sum(x)
        for marks in range(1 << len(edges)):
            if not all(marks & (1 << i) for i in boundary):
                continue
            expensive = bin(marks).count("1")
            assert sum(x) <= expensive
            assert sum(x[u]*x[v] for u,v in edges) <= 3*expensive
            tested += 1
    print("PASS  expansion, median inequality and marked boundaries =", tested)


def scalar_cuts():
    # Exhaust all indicator functions on one two-fiber, four-segment lift.
    vertices, _, fibers, children, _ = lift([0, 1], [(0, 1)])
    path = children[0, 1]
    for bits in product((0, 1), repeat=len(vertices)):
        cuts = [mean(abs(bits[x]-bits[y]) for x, y in seg) for seg in path]
        p = mean(bits[x] for x in fibers[0]+fibers[1])
        variation = 2*p*(1-p)
        assert variation <= 4*sum(cuts)
        assert abs(mean(bits[x] for x in fibers[0]) -
                   mean(bits[x] for x in fibers[1])) <= sum(cuts)
    print("PASS  single-step scalar cuts =", 2**len(vertices))


def w_line(mu, nu):
    # On the integer line the common uniform quantile coupling is optimal.
    # Every threshold must carry the difference of the two prefix masses.
    return sum(abs(sum(mu[:j])-sum(nu[:j])) for j in range(1, len(mu)))


def mix(laws):
    return tuple(mean(col) for col in zip(*laws))


def spread(mu):
    return min(sum(p*abs(x-z) for x, p in enumerate(mu)) for z in range(len(mu)))


def hierarchy():
    top = [(0, 2), (0, 3), (1, 2), (1, 3)]
    vertices, edges = list(range(4)), top
    steps = []
    for _ in range(3):
        vertices, edges, fibers, children, _ = lift(vertices, edges)
        steps.append((fibers, children))
    # Exact nonbinary distributions, induced by several deterministic maps.
    q = 4
    for mode in range(3):
        labels = [((x*x+3*x+7)//5 % 4, x % 4, int(x < 12)*3)[mode]
                  for x in vertices]
        laws = {x: tuple(Q(int(labels[x] == j)) for j in range(4)) for x in vertices}
        tests = list(product((0, 1), repeat=4))
        h = [(0, 1, 2, 3)] + tests
        energy = {e: tuple(Q(abs(t[labels[e[0]]]-t[labels[e[1]]])) for t in h)
                  for e in edges}
        scale = 1
        for fibers, children in reversed(steps):
            laws = {x: mix([laws[y] for y in ys]) for x, ys in fibers.items()}
            next_energy = {}
            scale *= q
            for e, path in children.items():
                next_energy[e] = mix([mix([energy[c] for c in seg]) for seg in path])
                u, v = e
                mu, nu = laws[u], laws[v]
                law = mix([mu, nu])
                assert w_line(mu, nu) <= scale*next_energy[e][0]
                assert abs(spread(mu)-spread(nu)) <= w_line(mu, nu)
                assert spread(law) >= (spread(mu)+spread(nu))/2
                for j, t in enumerate(h):
                    var = sum(law[x]*law[y]*abs(t[x]-t[y])
                              for x, y in product(range(4), repeat=2))
                    assert var <= 4*scale*next_energy[e][j]
            energy = next_energy
        # Top vertex law from the independent corner experiment.
        ancestors = list(range(4))
        for fibers, _ in steps:
            ancestors = [y for x in ancestors for y in fibers[x]]
        assert mix(laws.values()) == tuple(
            mean(int(labels[x] == j) for x in ancestors) for j in range(4))
        # Compute expected bottom cost again, now propagating weights forward.
        weight = {e: Q(1, 4) for e in top}
        for _, children in steps:
            weight = {c: weight[e]/(q*len(seg))
                      for e, path in children.items() for seg in path for c in seg}
            assert sum(weight.values()) == 1
        assert mean(energy[e][0] for e in top) == sum(
            w*abs(labels[u]-labels[v]) for (u,v), w in weight.items())
    print("PASS  three successive lifts, bottom edges =", len(edges))



def forests():
    # All simple graphs of order four and all nonnegative edge weights
    # from {0,1,2}. Use the exact worst density on each graph.
    edges = list(combinations(range(4), 2))
    sets = [set(S) for k in range(2, 5) for S in combinations(range(4), k)]
    count = 0
    for mask in range(1 << len(edges)):
        graph = [e for i,e in enumerate(edges) if mask & (1 << i)]
        density = max([Q(1)] + [Q(sum(x in S and y in S for x,y in graph),
                                  len(S)-1) for S in sets])
        for weights in product(range(3), repeat=len(graph)):
            comp = list(range(4))
            gain = total = added = 0
            for j,(w,(u,v)) in enumerate(sorted(zip(weights,graph), reverse=True), 1):
                total += w
                if comp[u] != comp[v]:
                    drop, keep = comp[v], comp[u]
                    comp = [keep if i == drop else i for i in comp]
                    added += 1
                    gain += w
                assert added*density >= j
            assert gain*density >= total
            count += 1
    print("PASS  weighted greedy forest cases =", count)


def partition_tails():
    # Here a*s = 1. A line metric with a tight part, separated inner
    # points and two outliers. Enumerate all empirical laws of size 12.
    points = (Q(0), Q(1,4), Q(2), Q(5), Q(17), Q(35))
    n = len(points)
    distance = [[abs(x-y) for y in points] for x in points]
    count = 0
    for bars in combinations(range(12+n-1), n-1):
        cuts = (-1,) + bars + (12+n-1,)
        mu = tuple(Q(y-x-1,12) for x,y in zip(cuts,cuts[1:]))
        costs = [sum(w*b for w,b in zip(mu,row)) for row in distance]
        m = min(costs)
        if not 1 <= m <= 4:
            continue
        h = distance[costs.index(m)]
        bad = [x for x in range(n) if h[x] > 16]
        var = sum(mu[x]*mu[y]*abs(h[x]-h[y]) for x,y in product(range(n),repeat=2))
        err = var/4
        assert sum(mu[x] for x in bad) <= err/3
        assert sum(mu[x]*h[x] for x in bad) <= 6*err
        # One allowed partition groups 0 with 1/4, then uses singletons.
        # Integrate the random threshold on [16,32] by its exact breakpoints.
        bounds = sorted(set([Q(16), Q(32)]+[z for z in h if 16 < z < 32]))
        expected_cut = Q(0)
        for low, high in zip(bounds, bounds[1:]):
            names = [max(1,x) if h[x] <= low else -1 for x in range(n)]
            masses = Counter()
            for label,w in zip(names,mu):
                masses[label] += w
            expected_cut += (high-low)/16 * (1-sum(x*x for x in masses.values()))
        pair = sum(p*w for p,w in zip(mu,costs))
        assert m <= pair <= Q(1,4) + 32*expected_cut + 16*err
        count += 1
    assert count > 0
    print("PASS  intermediate-spread laws with threshold and tail bounds =", count)

def stopping():
    # A binary tree with eight leaves, all ternary bottom energies.
    # Stop for expense or an earlier independent flag, with expense priority.
    B = Q(5, 4)
    count = 0
    for leaves in product((0, 1, 3), repeat=8):
        root = mean(leaves)
        for flags in (set(), {3, 4, 10}, {5, 13, 14}):
            active = [(1, leaves)]
            paid = Q(0)
            exposed = Q(0)
            while active:
                v, subtree = active.pop()
                m = len(subtree)
                if mean(subtree) > B:
                    paid += Q(m, 8)
                elif m > 1 and v not in flags:
                    for j in range(2):
                        child = subtree[j*m//2:(j+1)*m//2]
                        exposed += Q(m, 16)*int(mean(child) > B)
                        active.append((2*v+j, child))
            assert paid*B <= root
            assert exposed == (0 if root > B else paid)
            count += 1
    print("PASS  first-expense calculations =", count)


if __name__ == "__main__":
    constants()
    permutations_check()
    projections()
    forests()
    bundle_checks()
    scalar_cuts()
    hierarchy()
    partition_tails()
    stopping()
    print("All finite checks passed. The general argument is in the accompanying paper.")
