"""Generate low-side comparisons using grouped opposite pairs and frame moments."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import isqrt
from pathlib import Path

import certificate_g4_square_pyramid as core
from certificate_g4_disk_square_pyramid import disk_clip
from exact_subtrees import POTENTIALS
from shard_manifest import PROJECT, require_numerical_paths, shard_details

D, D2 = core.D, core.D2
GROUPS = (((0, 4), (2, 4)), ((1, 4), (3, 4)), ((0, 1), (0, 3), (1, 2), (2, 3)))
OPPOSITE = ((0, 2), (1, 3))
CUTOFFS = {'g3': Fraction(13,8), 'g6': Fraction(43,32), 'g10Sharp': Fraction(39,32)}



def _tangent_cofactor(n, t, u):
    return sum((j + 1) * (u ** (n - j)) * (t ** j) for j in range(n + 1))


def _pot_cofactor(pot, t, u):
    if pot == 'g3': return _tangent_cofactor(1, t, u)
    if pot == 'g4': return _tangent_cofactor(2, t, u)
    if pot == 'g5Flat': return _tangent_cofactor(3, t, u)
    if pot == 'g6': return _tangent_cofactor(4, t, u)
    if pot == 'g10Sharp': return _tangent_cofactor(8, t, u) + 13 * _tangent_cofactor(3, t, u) + 68
    raise ValueError(pot)


def _slope_at(pot, b):
    if pot == 'g3': return 3 * b**2
    if pot == 'g4': return 4 * b**3
    if pot == 'g5Flat': return 5 * b**4 - 25
    if pot == 'g6': return 6 * b**5
    if pot == 'g10Sharp': return 10 * b**9 + 65 * b**4 + 136 * b
    raise ValueError(pot)


def determinant_shape(pot, box, xyz, bases):
    if box[0][0] <= 0 or box[1][3] >= 0 or box[3][2] <= 0:
        return None
    ring_lo = min(bases[core.PAIR_INDEX[i, j]][0] for i, j in combinations(core.RING, 2))
    cross_lo = min(bases[core.PAIR_INDEX[min(i, j), max(i, j)]][0] for i in (0, 2) for j in core.RING)
    if ring_lo * 2 < D or cross_lo * 2 < 3 * D:
        return None
    pole = bases[core.PAIR_INDEX[0, 2]]
    axis_lo = (4 * D - pole[1]) // 4
    axis_hi = core.ceil_div(4 * D - pole[0], 4)
    if axis_lo <= 0:
        return None
    differences, axial = [], []
    for j in core.RING:
        left = bases[core.PAIR_INDEX[0, j]]
        right = bases[core.PAIR_INDEX[min(2, j), max(2, j)]]
        delta = left[0] - right[1], left[1] - right[0]
        differences.append(delta)
        axial.append(min(D, core.ceil_div(core.square(*delta)[1], 16 * axis_lo)))
    det = 0
    for i, j in combinations(range(3), 2):
        prod_lo, prod_hi = core.product(differences[i], differences[j])
        axial_lo = prod_lo // (16 * (axis_lo if prod_lo < 0 else axis_hi))
        axial_hi = core.ceil_div(prod_hi, 16 * (axis_lo if prod_hi > 0 else axis_hi))
        lo, hi = bases[core.PAIR_INDEX[core.RING[i], core.RING[j]]]
        projected_lo = (lo - 2 * D) // 2 - axial_hi
        projected_hi = core.ceil_div(hi - 2 * D, 2) - axial_lo
        det += (D - axial[i]) * (D - axial[j]) - core.square(projected_lo, projected_hi)[1]
    if det <= 0:
        return None
    disc = max(0, 9 * D**2 - 4 * det)
    rt = isqrt(disc)
    rt += rt**2 < disc
    f = Fraction((3 * D - rt) // 2, D)
    if f <= 0 or f > Fraction(3, 2):
        return None
    r_lo, c_lo, R_lo, Z_hi = Fraction(ring_lo, D), Fraction(cross_lo, D), Fraction(axis_lo, D), Fraction(sum(axial), D)
    ring_pts = [xyz[1], xyz[3], ((0, 0), (0, 0), (D, D))]
    Q_hi = Fraction(sum(core.square(
        sum(p[k][0] for p in ring_pts),
        sum(p[k][1] for p in ring_pts)
    )[1] for k in range(3)), D**2)
    k1 = _pot_cofactor(pot, 1, r_lo)
    k2 = _pot_cofactor(pot, 2, c_lo)
    s0, s1, s2 = _slope_at(pot, 0), _slope_at(pot, 1), _slope_at(pot, 2)
    A = 4 * s0 + 8 * k2 * f
    if A <= 0:
        return None
    for eta in (Fraction(1, 16), Fraction(2, 16), Fraction(4, 16), Fraction(6, 16), Fraction(8, 16), Fraction(12, 16), Fraction(1, 64)):
        C = s1 + k1 * (4 * (1 - eta) * f - Q_hi)
        D_val = 8 * k2 * R_lo - 3 * max(Fraction(0), k1 * (4 * (1 / eta - 1) * Z_hi + Q_hi) - s1)
        if D_val > 0 and A * C > (2 * s2) ** 2:
            return (f, eta)
    return None


def make_tree_builder(potential, extra_check=None, shape_check=None):
    original = POTENTIALS[potential.lower()]
    order = max(k for k, _ in original)
    coeffs = tuple((k, c*D**(order-k)) for k, c in original)

    def value(t):
        return sum(c*t**k for k,c in coeffs)

    def slope(t):
        return sum(k*c*t**(k-1) for k,c in coeffs)

    target = 6*value(2*D)+3*value(D)

    def moment_margin(bases, xyz):
        centroid = core.centroid_sq(xyz)
        first = 15*D + centroid//D
        second = core.frame_second_lower(xyz, centroid)
        margin = -target
        witness = ()
        for power, total in ((1,first),(2,second)):
            for t in core.contact_centers(bases,total,power):
                r = tuple(core.clamp(t,interval) for interval in bases)
                difference = total-sum(u**power for u in r)
                if power==2:
                    twice_slope = sum(k*c*t**(k-2) for k,c in coeffs)
                    term = twice_slope*difference//2
                else:
                    term = slope(t)*difference
                estimate = sum(map(value,r)) + term - target
                if estimate > margin:
                    margin = estimate
                    witness = ('firstMoment' if power==1 else 'secondMoment', Fraction(t,D))
        return margin, witness

    def grouped_margin(xyz, bases):
        p, q = [tuple((a+c,b+d) for (a,b),(c,d) in zip(xyz[i],xyz[j])) for i,j in OPPOSITE]
        horiz = sum(core.product(a,b)[0] for a,b in zip(p[:2],q[:2]))
        p,q = p[2],q[2]
        midp,midq = sum(p)//2,sum(q)//2
        contacts = tuple(max(0,t) for t in (2*D+midp,2*D+midq,2*D+(midp*midq+horiz)//(2*D)))
        slopes = tuple(slope(t) for t in contacts)
        sp,sq,sa = slopes
        constant = 4*D*(sp+sq+2*sa)-target
        constant += sum(value(bases[core.PAIR_INDEX[pair]][0]) for pair in OPPOSITE)
        for t,s,group in zip(contacts,slopes,GROUPS):
            for pair in group:
                u = core.clamp(t,bases[core.PAIR_INDEX[pair]])
                constant += value(u)-s*u
        margin = min(D*(constant+2*sp*x+2*sq*y)+2*sa*(x*y+horiz)
                     for x in p for y in q)//D
        return margin, ('grouped', *(Fraction(t,D) for t in contacts))

    def inspect(box):
        if any(a>b or c>d for a,b,c,d in box):
            return ('empty',),0
        norms,xyz=zip(*(core.stereo(r) for r in box))
        excluded=core.exclusion(box,norms)
        if excluded and excluded.startswith('exclude'):
            return ('exclude',int(excluded[-1])),0
        bases=tuple(core.north(box[i]) if j==4 else core.planar(box[i],box[j]) for i,j in core.PAIRS)
        margin,method=moment_margin(bases,xyz)
        if margin>0:
            return method,margin
        margin2,method2=grouped_margin(xyz,bases)
        if margin2 <= 0 and shape_check is not None and (witness := shape_check(box, xyz, bases)):
            return ('determinant', *witness), 0
        return method2 if margin2>0 else (), max(margin,margin2)

    @lru_cache(maxsize=10000)
    def analyze(box):
        b=core.clip(disk_clip(box))
        if extra_check is not None and (witness := extra_check(box, b)):
            return b, (witness, 0)
        return b,inspect(b)

    def accepted_leaf(box, result):
        _, (leaf, _) = result
        if not leaf:
            return None
        if leaf[0] in ('axisTail', 'twoNorth', 'cube'):
            return core.Node(leaf)
        plain, _ = inspect(core.clip(box))
        return core.Node(('plain', *plain) if plain else ('disk', *leaf))

    def visit(box, result, depth=0):
        clipped,(leaf,_) = result
        if leaf:
            return accepted_leaf(box, result)
        if depth>72:
            raise ValueError(f'Unresolved box at depth {depth}: {box}')
        widths=tuple(r[k+1]-r[k] for r in clipped for k in (0,2))
        maximum=max(widths)
        options=[]
        for axis,width in enumerate(widths):
            if 8*width < maximum or width < 2:
                continue
            kids=tuple((child,analyze(child)) for child in core.children(box,axis))
            scores=[a[1][1] for _,a in kids]
            closed=sum(bool(a[1][0]) for _,a in kids)
            score=1600*D*min(scores)+200*D*sum(scores)+100*target*width+160*target*D*closed
            options.append((score,-axis,kids))
        _, neg_axis, branches = max(options)
        lower, upper = (visit(child, analysis, depth+1) for child,analysis in branches)
        return core.Node(axis=max(0,-neg_axis-1),lower=lower,upper=upper,
                         size=1+lower.size+upper.size)

    return analyze, accepted_leaf, visit


def tree_for(potential, root):
    cutoff = int(CUTOFFS[potential]*D)
    analyze, _, visit = make_tree_builder(potential, shape_check=lambda b, x, bs: determinant_shape(potential, b, x, bs))
    axis,*others=core.scaled_box(shard_details(potential,'root0',root)['replay_bounds'])
    initial=((axis[0],min(axis[1],cutoff),*axis[2:]),*others)
    return visit(initial,analyze(initial))

def certificate_text(node):
    if not node.leaf:
        return f'.split {node.axis} ({certificate_text(node.lower)}) ({certificate_text(node.upper)})'
    mode, rule, *args = node.leaf
    disk = 'true' if mode == 'disk' else 'false'
    params = ''.join(f' ({v.numerator}/{v.denominator})' if isinstance(v, Fraction) else f' {v}'
                     for v in args)
    return f'.leaf {disk} (.{rule}{params})'


def leaf_rules(node):
    if node.leaf:
        yield tuple(node.leaf[:2])
    else:
        yield from leaf_rules(node.lower)
        yield from leaf_rules(node.upper)


def write_delivery(potential, root, tree, target, *, certificate=certificate_text,
                   replayer='GroupedMomentReplay', cutoff=None, generator=None):
    core.ROOT = root
    core.MODULE = f'{potential}_root0_{root}'
    core.NAMESPACE = f'FivePointEnergy.Tasks.G6.Batches.{core.MODULE}'
    core.REPLAY = f'FivePointEnergy.Tasks.G6.{replayer}'
    generator = generator or 'certificate_grouped_moment_below.py'
    core.GENERATED = f'/-! Generated by `scripts/g6/{generator}`. -/'
    core.certificate_text = certificate
    chunks, modules = core.write_delivery(tree, target, 41, 350)
    folder = target / core.MODULE
    region = 'A' if root.startswith('0') else 'B−'
    cutoff = cutoff or CUTOFFS[potential]
    cutoff_text = f'{cutoff.numerator}/{cutoff.denominator}'
    target_cutoff = CUTOFFS[potential]
    target_text = f'{target_cutoff.numerator}/{target_cutoff.denominator}'
    tail = ('(by simpa only [Rat.cast_div, Rat.cast_ofNat] using h)' if cutoff == CUTOFFS[potential]
            else f'((show ({target_text} : ℝ) ≤ ({cutoff_text} : ℝ) by norm_num).trans\n'
                 '        (by simpa only [Rat.cast_div, Rat.cast_ofNat] using h))')
    for path in sorted(folder.glob('*.lean')) + [target / f'{core.MODULE}.lean']:
        text = path.read_text(encoding='utf-8').replace('.g4 ', f'.{potential} ')
        text = text.replace('open QuarticShapeReplay', f'open {replayer}')
        text = text.replace('QuarticShapeReplay.', 'PairBatches.BinaryMomentReplay.')
        text = text.replace('Strict quartic comparison on retained A root 0133131',
                            f'Strict potential comparison on retained {region} root {root}')
        if path.name == 'Base.lean':
            text = text.replace(f'public import {core.REPLAY}\n', f'public import {core.REPLAY}\n'
                                'public import FivePointEnergy.Tasks.G6.PairBatches.SecondMomentReplay\n')
            text = text.replace('def boxAt := PairBatches.BinaryMomentReplay.subBox shardRoot',
                                f'def checkedRoot : Block := PairBatches.SecondMomentReplay.checkedRoot shardRoot ({cutoff_text})\n'
                                'def boxAt := PairBatches.BinaryMomentReplay.subBox checkedRoot')
        if path.name == 'Data.lean':
            text = text.replace(f'private theorem rootComparison : StrictOnBlock .{potential} shardRoot',
                                f'private theorem checkedComparison : StrictOnBlock .{potential} checkedRoot')
            text = text.replace('theorem comparison :',
                f'private theorem rootComparison : StrictOnBlock .{potential} shardRoot :=\n'
                f'  PairBatches.SecondMomentReplay.full_root_sound (cutoff := {cutoff_text})\n'
                f'    (fun q h => SecondMomentTail.energy_{potential}_gt_of_x q\n'
                f'      {tail}) checkedComparison\n\n'
                'theorem comparison :')
        path.write_text(text, encoding='utf-8')
    return chunks, modules


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('potential', choices=CUTOFFS)
    parser.add_argument('paths', nargs='+')
    parser.add_argument('--output', type=Path, default=PROJECT / 'FivePointEnergy/Tasks/G6/Batches')
    args = parser.parse_args()
    require_numerical_paths(args.potential, 'root0', args.paths)
    for root in args.paths:
        tree = tree_for(args.potential, root)
        counts = dict(Counter(leaf_rules(tree)))
        print(root, (tree.size+1)//2, counts, write_delivery(args.potential, root, tree, args.output), flush=True)


if __name__ == '__main__':
    main()
