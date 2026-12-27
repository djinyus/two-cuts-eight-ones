"""Emit the 45 Lean case proofs from marks18.json.gz.

Each binary node compares sums of subsets of the 19 gaps. At a leaf
the plan specifies the cuts and a packet lemma. A list of indices
selects linear inequalities to add before calling omega. Grouping and
module boundaries are deterministic, including when inputs have ties.
This module is called in a temporary directory by prepare.py.
"""
import gzip
import json
from pathlib import Path
import sys
certificate = Path(__file__).resolve().parents[1] / 'checker' / 'marks18.json.gz'

data = json.loads(gzip.decompress(certificate.read_bytes()))
F = data['plans']
rules = data['types']
alphabet = 'abcdefghijklmnopqrstuvw'


def plus(x):
    return '+'.join(x) or '0'


def show(row, x):
    return plus((v for v, k in zip(x, row) if k < 0)) + ' ≤ ' + plus((v for v, k in zip(x, row) if k > 0))


def seq(x):
    return '[' + ','.join(x) + ']'


def layname(t):
    return 'layout' + ''.join(map(str, t))


def args(x):
    return ' '.join(x)
v = alphabet[:19]


def guard(p, order=-2):
    r, S = max(rules[p], key=lambda t: len(t[1]))
    return (plus(v[-1 - r] + ''.join((v[i] for i in S))), plus(v[r] + ''.join((v[-1 - i] for i in S))))


def row(s):
    return tuple((int(k) - 1 for k in s))


def ordinary(k):
    """Place three strips in one of the three allowed orders."""
    i, j, t, kind = k
    if kind == 0:
        a, b, c = (v[:i + 1], v[i + 1:j], v[j:])
        term = 'swap_outer'
        y = c + b + a
        d = ' (by simp) (by simp)'
    if kind == 1:
        a, b, c = (v[:i], v[i:j], v[j:])
        term = 'swap_left'
        y = b + a + c
        d = ' (by simp)'
    if kind == 2:
        a, b, c = (v[:i + 1], v[i + 1:j + 1], v[j + 1:])
        term = 'swap_right'
        y = a + c + b
        d = ' (by simp)'
    return [f'refine {term} (a:={seq(a)}) (b:={seq(b)}) (c:={seq(c)}){d} ?_', f'apply {layname(t)} {args(y)} <;> omega']


def att(k):
    """Attach an even strip at the front or the back of a rotated remainder."""
    _, i, side, shift, t = k
    y = v[::-1] if side else v
    a, b = (y[:i], y[i:])
    z = '0' + a if shift else a + '0'
    return (['apply opposite'] if side else []) + [f'refine put_first (a:={seq(a)}) (b:={seq(b)}) (by simp) (by simp) ?_ (length{len(b)} _ rfl)', 'apply Or.' + ('inr' if shift else 'inl'), f'apply {layname(t)} {args(z)} <;> omega']


def branch(t):
    return not isinstance(t, int)


def leaves(t):
    return leaves(t[1]) + leaves(t[2]) if branch(t) else 1
tags = ['Kind' + str(i) for i in range(9)]


def build(tag, t, certs):
    seen = [0]

    def present(u, path):
        """Form the specified sum as a balanced tree of Lean terms."""
        z = u
        ids = ['_x₁', '_x₂', '_y₁', '_y₂'] + (['_hs'] if tag[0] == tag[1] else [])
        neg = [False] * len(ids)
        for name, e in path:
            ids.append(name)
            neg.append(e.startswith('¬'))
        used = sorted(set(z))
        if len(used) <= 2:
            return '(by clear * - ' + ' '.join((ids[i] for i in used)) + '; omega)'

        def times(i):
            a = ids[i] if not neg[i] else '(le_of_not_ge ' + ids[i] + ')'
            return a if z.count(i) == 1 else f'(useMul {z.count(i)} {a})'

        def add(ys):
            if len(ys) == 1:
                return times(ys[0])
            k = len(ys) // 2
            return '(useSum ' + add(ys[:k]) + ' ' + add(ys[k:]) + ')'
        return '(by have he := ' + add(used) + '; clear * - he; omega)'
    p, q, order = (int(tag[0]), int(tag[1]), -2)
    base = 'branch' + tag[:2]
    types = [(nm, f'{tags[s]} {args(u)}') for nm, s, u in [('hx', p, v[:8]), ('hy', q, v[::-1][:8])]]
    if p == q:
        types.append(('_hs', ' ≤ '.join(guard(p, order))))
    lemmas = []
    idx = [0]

    def sub(t, path, root=False):
        """Name a subtree and abstract over the comparisons on its path."""
        idx[0] += 1
        name = base + ('' if root else '_' + str(idx[0]))
        params = types + path
        lines = ['set_option maxHeartbeats 13500000 in', f'lemma {name} ({args(v)} : ℕ)']
        for nm, formula in params:
            lines.append('    (' + nm + ' : ' + formula + ')')
        lines += ['    : Good ' + seq(v) + ' := by']
        rows = render(t, path, 0)
        if any(('exact layout' in r or 'exact dom' in r for r in rows)):
            if any(('exact branch' in r for r in rows)):
                rows = ['obtain ⟨_x₁,_x₂⟩ := And.intro hx.1 hx.2', 'obtain ⟨_y₁,_y₂⟩ := And.intro hy.1 hy.2'] + rows
            else:
                rows = ['obtain ⟨_x₁,_x₂⟩ := hx', 'obtain ⟨_y₁,_y₂⟩ := hy'] + rows
        lines += ['  ' + r for r in rows]
        lemmas.append('\n'.join(lines))
        return 'exact ' + name + ' ' + args('_' * 19) + ' ' + ' '.join((nm for nm, _ in params))

    def render(t, path, dep):
        if dep >= 1 and (leaves(t) >= 22 or (dep >= 6 and leaves(t) > 3)):
            return [sub(t, path)]
        if not branch(t):
            key = F[t]
            a = att(key) if key[0] == 'a' else [f'exact dom{key[1]} ' + args('_' * 19)] if key[0] == 'd' else ordinary(key)
            ps = certs[seen[0]]
            seen[0] += 1
            a[-1] = a[-1].split(' <')[0].replace('apply layout', 'exact layout')
            return a + ['  ' + present(e, path) for e in ps]
        i, l, h = t
        r = row(i)
        assert max(map(abs, r)) == 1
        nm = '_u' + str(len(path))
        f = show(r, v)
        lines = [f'by_cases {nm} : {f}']
        for u, b in [(l, f), (h, '¬ (' + f + ')')]:
            a = render(u, path + [(nm, b)], dep + 1)
            lines += ['· ' + a[0]] + ['  ' + s for s in a[1:]]
        return lines
    sub(t, [], True)
    assert seen[0] == len(certs)
    root = Path(sys.argv[1]) / 'EighteenParts'
    root.mkdir(exist_ok=True)

    def emit(j, block, previous):
        name = f'Proof{tag}_{j}'
        filename = root / (name + '.lean')
        header = 'import EighteenParts.' + previous if previous else 'import MoreLayouts\nimport DominantMore'
        header += '\n\nnamespace HalfZero.Strips.Eighteen\n\n'
        filename.write_text(header + '\n\n'.join(block) + '\n\nend HalfZero.Strips.Eighteen\n', encoding='utf-8', newline='\n')
        return name
    b = []
    last = ''
    j = 0
    z = 0
    # Case 01 was the pilot. Preserve its two larger module boundaries.
    limit = 990000 if tag == '01' else 287000
    for a in lemmas:
        if z + len(a) > limit and b:
            last = emit(j, b, last)
            j += 1
            b = []
            z = 0
        b.append(a)
        z += len(a)
    if b:
        last = emit(j, b, last)
    return last


def split(t, witnesses):
    """Extract the preorder list of leaf witnesses and a tree of plan indices."""
    if len(t) == 2:
        witnesses.append(t[1])
        return t[0]
    r, x, y = t
    return (r, split(x, witnesses), split(y, witnesses))
for tag in sorted(data['trees']):
    witnesses = []
    build(tag, split(data['trees'][tag], witnesses), witnesses)
print('case trees', len(data['trees']), 'plans', len(F))
