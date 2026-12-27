"""Emit the Lean proofs for six pairs of runs from runs12.json.gz.

Each plan specifies how the two copies of a common strand traverse
the three pieces. We separate vertex degree equations, construction
of the two shuffles and the decision tree to keep the imports small.
The resulting Lean declarations use natural numbers throughout.
This module is called in a temporary directory by prepare.py.
"""
import gzip
import itertools
import json
import math
from pathlib import Path
import sys
certificate = Path(__file__).resolve().parents[1] / 'checker' / 'runs12.json.gz'

out = Path(sys.argv[1]) / 'MatchedRuns'
out.mkdir(parents=True, exist_ok=True)
n = 6
X = 'abcdef'
Y = 'ghijkl'
V = X + Y

D = json.loads(gzip.decompress(certificate.read_bytes()))
graphs = {}


def parse(p):
    """Extract two tagged edge sets and a common strand from a cut plan."""
    i, j, o, S = p
    layout = list(itertools.permutations(range(3)))[o]
    orig = [list(range(i + 1)), list(range(i, j + 1)), list(range(j, 2 * n))]
    t = [(l, k) for l in layout for k in orig[l]]
    g = [{}, {}]
    occ = [[] for _ in t]
    bits = []
    strand = []
    for a, b, w in S:
        j = t[a][1] % 2
        assert j == t[b][1] % 2
        edge = tuple(sorted([t[a][1] // 2, t[b][1] // 2]))
        assert edge not in g[j]
        g[j][edge] = tuple(w)
        tag = (j, edge)
        occ[a].append((0, tag))
        occ[b].append((1, tag))
        strand.append(tag)
    for h in g:
        z = tuple(sorted(h.items()))
        if z not in graphs:
            graphs[z] = len(graphs)
    pieces = [[], [], []]
    ids = {}
    L = []
    for j, h in enumerate(g):
        for k, e in enumerate(sorted(h)):
            ids[j, e] = 'xy'[j] + str(k)
        L.append(graphs[tuple(sorted(h.items()))])
    for (l, _), seq in zip(t, occ):
        for v, z in sorted(seq, key=lambda p: p[0]):
            pieces[l].append(z)
            bits.append(v)
    if o == 0:
        pieces = [[], [], sum(pieces, [])]
        o = 2
    if o == 3:
        pieces = [pieces[0], pieces[1] + pieces[2], []]
        o = 2
    if o == 4:
        pieces = [pieces[0] + pieces[1], pieces[2], []]
        o = 2
    assert o in (1, 2, 5)
    return (L, ids, pieces, bits, strand, o)
P = [parse(p) for p in D['plans']]
G = list(graphs)


def args(v):
    return ' '.join(v)


def names(c):
    return [c + str(i) for i in range(n)]


def total(v):
    return '+'.join(v) or '0'


def show(r, v):
    return total((x for x, c in zip(v, r) if c < 0)) + ' ≤ ' + total((x for x, c in zip(v, r) if c > 0))


def degrees(g, var):
    return [total((k for k, (t, w) in zip(var, g) for j in t if i == j)) for i in range(n)]


def eqargs(l):
    return args(('(' + e + ')' if '+' in e else e for e in l))


def dec(i):
    """Write the natural degree realization of a graph on six runs."""
    g = G[i]
    v = X
    t = names('x')
    h = []
    w = []
    for j, (e, r) in enumerate(g):
        if min(r) < 0:
            h.append('(_h' + str(j) + ' : ' + show(r, v) + ')')
        neg = total((x for x, c in zip(v, r) if c < 0))
        pos = total((x for x, c in zip(v, r) if c > 0))
        if max(map(abs, r)) == 1:
            assert all(r)
            pos = 'mid'
        w.append(pos if neg == '0' else f'{pos}-({neg})')
    gs = ' ∧ '.join((x + ' = ' + f for x, f in zip(v, degrees(g, t))))
    return ['set_option maxHeartbeats 950000 in', f'lemma deg{i} ({args(v)} : ℕ) (he : Even ({total(v)})) ' + args(h) + ' :', f'    ∃ {args(t)} : ℕ, {gs} := by', '  obtain ⟨mid, hm⟩ := he', '  refine ⟨' + ','.join(w + ['?_'] * n) + '⟩ <;> omega']


def layout(i):
    (a, b), ids, parts, bits, s, o = P[i]
    x = names('x')
    y = names('y')
    d0 = degrees(G[a], x) + degrees(G[b], y)
    d = [None] * len(d0)
    line = [ids[z] for part in parts for z in part]
    for k in range(n):
        for j in [k, n + k]:
            u = d0[j].split('+')
            q = line[:len(u)]
            line = line[len(u):]
            assert sorted(u) == sorted(q)
            d[j] = total(q)
    assert not line
    f = lambda t: '[' + ','.join((f'run {z[0]} {ids[z]}' for z in t)) + ']'
    pr = {1: 'acb', 2: 'bac', 5: 'cba'}[o]
    term = '.start'
    for u in bits[::-1]:
        term = '(.%s %s)' % (['fst', 'snd'][u], term)
    return [f'lemma plan{i} ({args(x + y)} : ℕ) : Twelve {eqargs(d)} := by', f'  refine {pr} (s:={f(s)})', '    ' + args(map(f, parts)) + ' ?_ ?_', '  · simp [run_add]', '  · exact ' + term]


def canon(w):
    d = max(map(abs, w))
    return tuple((x // d for x in w))


def leaf(t, path):
    """Discharge the degree inequalities and apply the chosen interleaving."""
    i, ds = t
    (a, b), ids, parts, bits, s, o = P[i]
    pc = [{}, {}]
    for (c, e), proof in zip(s, ds):
        pc[c][e] = proof
    proof = []
    eqs = []
    for l, (v, z, u, g) in enumerate([(X, 'x', 'hx', a), (Y, 'y', 'hy', b)]):
        hs = [(name, tuple(r)) for name, r, side in path if side == l]
        terms = []
        for e, w in G[g]:
            if min(w) >= 0:
                continue
            d, q = pc[l][e]
            assert q
            if len(q) == 1 and hs[q[0]][1] == canon(w):
                terms.append(hs[q[0]][0])
                continue
            used = sorted(set(q))
            names1 = args((hs[k][0] for k in used))
            terms.append('(by clear * - ' + names1 + '; omega)')
        tag = ['q' + z + str(j) for j in range(n)]
        eqs += tag
        pr = '  obtain ⟨' + ','.join(names(z) + tag) + '⟩ := deg' + str(g) + ' ' + args(v) + ' ' + u + ' ' + args(terms)
        proof.append(pr.strip())
    proof += ['rw [' + ','.join(eqs) + ']', 'simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using plan' + str(i) + ' ' + args(names('x') + names('y'))]
    return proof


def size(t):
    return 1 if len(t) == 2 else size(t[2]) + size(t[3])
LEMMAS = []
cid = [0]


def branch(t, path, root=False):
    u = cid[0]
    cid[0] += 1
    name = 'paired_six' if root else 'arms' + str(u)
    lines = ['set_option maxHeartbeats 9000000 in', ('theorem' if root else 'lemma') + f' {name} ({args(V)} : ℕ)', f'    (hx : Even ({total(X)})) (hy : Even ({total(Y)}))']
    for val, u, c in path:
        lines.append(f'    ({val} : {show(u, [X, Y][c])})')
    lines.append(f'    : Twelve {args(V)} := by')
    lines += ['  ' + s for s in render(t, path, 0)]
    LEMMAS.append(lines)
    return 'exact ' + name + ' ' + args(V) + ' hx hy ' + args((nm for nm, w, c in path))


def render(t, path, d):
    if d > 0 and (size(t) > 9 or (d >= 5 and size(t) > 1)):
        return [branch(t, path)]
    if len(t) == 2:
        return leaf(t, path)
    c, u, p, q = t
    a, b = show(u, [X, Y][c]).split(' ≤ ')
    nm = '_t' + str(len(path))
    ls = [f'rcases le_total ({a}) ({b}) with {nm}|{nm}']
    for w, z in [(u, p), ([-x for x in u], q)]:
        ks = render(z, path + [(nm, w, c)], d + 1)
        ls += ['· ' + ks[0]] + ['  ' + h for h in ks[1:]]
    return ls


def emitted(name, items, imp):
    d = out / (name + '.lean')
    d.write_text(''.join((f'import MatchedRuns.{k}\n' for k in imp)) + '\nnamespace HalfZero.Arcs\n\n' + '\n\n'.join(('\n'.join(x) for x in items)) + '\n\nend HalfZero.Arcs\n', encoding='utf-8', newline='\r\n')


def partition(prefix, m, limit, f, imp):
    """Split long lists of independent lemmas into fixed size modules."""
    k = math.ceil(m / limit)
    names = []
    for i in range(k):
        u = prefix + str(i)
        emitted(u, (f(z) for z in range(m * i // k, m * (i + 1) // k)), imp)
        names.append(u)
    return names
g = partition('Weights', len(G), 2500, dec, ['Core'])
p = partition('Drawing', len(P), 2350, layout, ['Core'])
branch(D['tree'], [], True)
m = len(LEMMAS)
print('graphs', len(G), 'plans', len(P), 'tree lemmas', m)
k = math.ceil(m / 525)
u = g + p
a = []
for i in range(k):
    h = 'Done' if i + 1 == k else 'Cover' + str(i)
    emitted(h, LEMMAS[m * i // k:m * (i + 1) // k], u)
    u = [h]
    a.append(h)
