"""Generate signed-quintic binary certificates with outward dyadic bounds."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

import certificate_g4_square_pyramid as core
from certificate_g4_disk_square_pyramid import disk_clip
from shard_manifest import PROJECT, require_numerical_paths, shard_details

D, D2 = core.D, core.D2
TARGET = -180 * D**5
CUTOFF = 3 * D // 2
SQUARE_CONTACTS = tuple(int(Fraction(t)*D) for t in
                        ('3/2', '25/16', '13/8', '27/16', '7/4', '15/8', '2', '9/4'))
GROUPS = (((0, 4), (2, 4)), ((1, 4), (3, 4)), ((0, 1), (0, 3), (1, 2), (2, 3)))
OPPOSITE = ((0, 2), (1, 3))


def value(u):
    return u**5 - 25 * D**4 * u


def slope(u):
    return 5 * u**4 - 25 * D**4


def residual(t, interval):
    c = core.clamp(t, interval)
    return value(c) - slope(t) * c


def moment_margin(bases, xyz):
    centroid = core.centroid_sq(xyz)
    first = 15 * D + centroid // D
    second = core.frame_second_lower(xyz, centroid)
    first_contacts = {max(CUTOFF, t) for t in core.contact_centers(bases, first, 1)}
    margins = [(sum(residual(t, interval) for interval in bases) + slope(t) * first - TARGET,
                'firstMoment', t) for t in first_contacts]
    for t in SQUARE_CONTACTS:
        contacts = [core.clamp(t, interval) for interval in bases]
        estimate = sum(map(value, contacts)) + slope(t) * (second - sum(c*c for c in contacts)) // (2*t)
        margins.append((estimate - TARGET, 'secondMoment', t))
    return max(margins)


def square_margin(xyz, bases):
    p, q = [tuple((a+c, b+d) for (a, b), (c, d) in zip(xyz[i], xyz[j])) for i, j in OPPOSITE]
    products = [core.product(a, b) for a, b in zip(p[:2], q[:2])]
    low, high = (sum(z) for z in zip(*products))
    p, q = p[2], q[2]
    m, n = sum(p)//2, sum(q)//2
    ts = (max(0, 2*D+m), max(0, 2*D+n), max(0, 2*D+(m*n+low)//(2*D)))
    sp, sq, sa = map(slope, ts)
    horizontal = low if sa >= 0 else high
    constant = sum(slope(0) * bases[core.PAIR_INDEX[pair]][1] for pair in OPPOSITE)
    for t, group in zip(ts, GROUPS):
        constant += sum(residual(t, bases[core.PAIR_INDEX[pair]]) for pair in group)
    constant += 4*D*(sp+sq+2*sa) - TARGET
    margin = min(D*(constant+2*sp*pz+2*sq*qz)+2*sa*(pz*qz+horizontal)
                 for pz in p for qz in q) // D
    return margin, ts


def inspect(box):
    if any(a > b or c > d for a, b, c, d in box):
        return ('empty',), 0
    norms, xyz = zip(*(core.stereo(r) for r in box))
    excluded = core.exclusion(box, norms)
    if excluded and excluded.startswith('exclude'):
        return ('exclude', int(excluded[-1])), 0
    bases = tuple(core.north(box[i]) if j == 4 else core.planar(box[i], box[j]) for i, j in core.PAIRS)
    margin, method, contact = moment_margin(bases, xyz)
    if margin > 0:
        return (method, Fraction(contact, D)), margin
    grouped, contacts = square_margin(xyz, bases)
    if grouped > 0:
        return ('grouped', *(Fraction(t, D) for t in contacts)), grouped
    return (), max(margin, grouped)


def tree_for(root):
    @lru_cache(maxsize=14000)
    def analyze(box):
        clipped = core.clip(disk_clip(box))
        return clipped, inspect(clipped)

    def visit(box, result, depth=0):
        clipped, (leaf, _) = result
        if leaf:
            plain, _ = inspect(core.clip(box))
            if plain:
                return core.Node(('plain', *plain))
            return core.Node(('disk', *leaf))
        if depth > 52:
            raise ValueError(f'Unresolved box at depth {depth}: {box}')
        widths = tuple(r[k+1] - r[k] for r in clipped for k in (0, 2))
        maximum = max(widths)
        options = []
        for axis, width in enumerate(widths):
            if 8*width < maximum or width < 2:
                continue
            branches = tuple((child, analyze(child)) for child in core.children(box, axis))
            strengths = [analysis[1][1] for _, analysis in branches]
            score = (sum(bool(analysis[1][0]) for _, analysis in branches),
                     1600*D*min(strengths) + 200*D*sum(strengths) + 96*abs(TARGET)*width)
            options.append((score, -axis, branches))
        _, neg_axis, branches = max(options)
        lower, upper = (visit(child, analysis, depth+1) for child, analysis in branches)
        return core.Node(axis=max(0, -neg_axis-1), lower=lower, upper=upper,
                         size=1+lower.size+upper.size)

    axis, *others = core.scaled_box(shard_details('g5Flat', 'root0', root)['replay_bounds'])
    initial = ((axis[0], min(axis[1], CUTOFF), *axis[2:]), *others)
    return visit(initial, analyze(initial))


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


def write_delivery(root, tree, target):
    core.ROOT = root
    core.MODULE = f'g5Flat_root0_{root}'
    core.NAMESPACE = f'FivePointEnergy.Tasks.G6.Batches.{core.MODULE}'
    core.REPLAY = 'FivePointEnergy.Tasks.G6.FlatGroupedReplay'
    core.GENERATED = '/-! Generated by `scripts/g6/certificate_g5flat_1132031_compact.py`. -/'
    core.certificate_text = certificate_text
    chunks, modules = core.write_delivery(tree, target, 41, 350)
    folder = target / core.MODULE
    region = 'A' if root.startswith('0') else 'B−'
    for path in sorted(folder.glob('*.lean')) + [target / f'{core.MODULE}.lean']:
        text = path.read_text(encoding='utf-8').replace('.g4 ', '.g5Flat ')
        text = text.replace('open QuarticShapeReplay', 'open FlatGroupedReplay')
        text = text.replace('QuarticShapeReplay.', 'PairBatches.BinaryMomentReplay.')
        text = text.replace('Strict quartic comparison on retained A root 0133131',
                            f'Strict signed-quintic comparison on retained {region} root {root}')
        if path.name == 'Base.lean':
            text = text.replace(f'public import {core.REPLAY}\n', f'public import {core.REPLAY}\n'
                                'public import FivePointEnergy.Tasks.G6.PairBatches.BelowReplay\n')
            text = text.replace('def boxAt := PairBatches.BinaryMomentReplay.subBox shardRoot',
                                'def checkedRoot : Block := PairBatches.BelowReplay.checkedRoot shardRoot (3/2)\n'
                                'def boxAt := PairBatches.BinaryMomentReplay.subBox checkedRoot')
        if path.name == 'Data.lean':
            text = text.replace('private theorem rootComparison : StrictOnBlock .g5Flat shardRoot',
                                'private theorem checkedComparison : StrictOnBlock .g5Flat checkedRoot')
            text = text.replace('theorem comparison :',
                'private theorem rootComparison : StrictOnBlock .g5Flat shardRoot :=\n'
                '  PairBatches.BelowReplay.full_root_sound (cutoff := 3/2)\n'
                '    (fun q h => PairTangent.energy_g5Flat_gt_of_x q\n'
                '      (by simpa only [Rat.cast_div, Rat.cast_ofNat] using h)) checkedComparison\n\n'
                'theorem comparison :')
        path.write_text(text, encoding='utf-8')
    return chunks, modules


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('paths', nargs='+')
    parser.add_argument('--output', type=Path, default=PROJECT / 'FivePointEnergy/Tasks/G6/Batches')
    args = parser.parse_args()
    require_numerical_paths('g5Flat', 'root0', args.paths)
    for root in args.paths:
        tree = tree_for(root)
        counts = dict(Counter(leaf_rules(tree)))
        print(root, (tree.size+1)//2, counts, write_delivery(root, tree, args.output), flush=True)


if __name__ == '__main__':
    main()
