"""Reuse a quartic root's exact split boxes and certify them for the sixth power."""

from argparse import ArgumentParser
from ast import literal_eval
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path
import re

from certificate_g4_a_pair import Tree
from certificate_g4_disk_below import extend_replay_chains
from certificate_g4_disk_square_pyramid import determinant_weights
from certificate_grouped_moment_below import (
    D, certificate_text, core, make_tree_builder, write_delivery,
)
from shard_manifest import PROJECT, require_numerical_paths, shard_details
from sextic_residual_mask import transform


BATCHES = PROJECT / 'FivePointEnergy/Tasks/G6/Batches'
SOURCE_CUTOFF = Fraction(3, 2)
SEXTIC_CUTOFF = 43 * D // 32
CHUNK = re.compile(r'\(boxAt (\[[^\]]*\])\) :=\s+sound _ (.*?)\s+\(by decide \+kernel\)', re.S)
TOKEN = re.compile(r'\.(split)\s+(\d+)|\.(?:exclude|empty|cube|regional|shape|'
                   r'squarePyramid|firstMoment|secondMoment|determinant)\b')


def read_quartic_tree(folder, root):
    """Recover the seven-axis subdivision, discarding quartic witnesses."""
    source = folder / f'g4_root0_{root}'
    roster = json.loads(source.with_suffix('.json').read_text(encoding='utf-8-sig'))
    if roster['paths'] != [root]:
        raise ValueError(f'Expected a one-root source certificate for {root}')
    base = (source / 'Base.lean').read_text(encoding='utf-8-sig')
    if 'checkedRoot shardRoot (3/2)' not in base:
        raise ValueError(f'Unexpected source cutoff for {root}')

    chunks, splits = {}, {}

    def split(axis, children):
        return Tree(axis, sum(c.leaves for c in children), children)

    def decode(tokens):
        token = next(tokens)
        if token[1] is None:
            return Tree(7, 1)
        axis = int(token[2])
        if axis not in range(7):
            raise ValueError(f'Invalid split axis {axis}')
        return split(axis, (decode(tokens), decode(tokens)))

    for path in sorted(source.glob('Replay*.lean')):
        for address, expression in CHUNK.findall(path.read_text(encoding='utf-8-sig')):
            address = tuple(literal_eval(address.replace('false', 'False').replace('true', 'True')))
            for i, (axis, side) in enumerate(address):
                if axis not in range(7) or not isinstance(side, bool) or splits.setdefault(address[:i], axis) != axis:
                    raise ValueError(f'Inconsistent source split at {address[:i]}')
            tokens = iter(TOKEN.finditer(expression))
            if address in chunks:
                raise ValueError(f'Duplicate source chunk at {address}')
            chunks[address] = decode(tokens)
            if next(tokens, None) is not None:
                raise ValueError(f'Unexpected certificates following {address}')

    def join(address):
        if address in chunks:
            if address in splits:
                raise ValueError(f'Overlapping source chunks at {address}')
            return chunks.pop(address)
        axis = splits[address]
        return split(axis, (join((*address, (axis, False))), join((*address, (axis, True)))))

    tree = join(())
    if chunks or roster['leaf_counts'] != [tree.leaves]:
        raise ValueError(f'Source partition does not match the roster for {root}')
    return tree


def analytic_leaf(raw, _):
    if raw[0][0] >= SEXTIC_CUTOFF:
        return ('axisTail',)
    if any(32 * (max(0, a, -b)**2 + max(0, c, -d)**2) >= 45 * D**2
           for a, b, c, d in raw[1:]):
        return ('twoNorth',)
    radius = D // 48
    lo = 577350 * D // 1_000_000
    hi = core.ceil_div(577351 * D, 1_000_000)
    local = (
        (D-radius, D+radius, 0, 0),
        (-radius, radius, -lo-radius, -hi+radius),
        (-D-radius, -D+radius, -radius, radius),
        (-radius, radius, hi-radius, lo+radius),
    )
    if all(l <= a <= b <= h and m <= c <= d <= n
           for (a, b, c, d), (l, h, m, n) in zip(core.clip(raw), local, strict=True)):
        return ('cube',)


def sextic_tree(root, source, *, scout=False):
    axis, *other = core.scaled_box(shard_details('g6', 'root0', root)['replay_bounds'])
    box = ((axis[0], min(axis[1], 3 * D // 2), *axis[2:]), *other)
    def shape(box, xyz, bounds):
        return determinant_weights(box, xyz, bounds, degree=6)

    analyze, accepted, refine = make_tree_builder('g6', analytic_leaf, shape)
    counts = Counter(source_leaves=source.leaves)
    failures = []

    def visit(old, box):
        check = analyze(box)
        if leaf := accepted(box, check):
            counts['reused_terminal'] += 1
            counts['pruned_source_leaves'] += old.leaves - 1
            return leaf
        if not old.children:
            counts['open_source_leaves'] += 1
            if not scout:
                try:
                    result = refine(box, check)
                    counts['refined_leaves'] += (result.size + 1) // 2
                    return result
                except ValueError as error:
                    failures.append(str(error))
            return core.Node(('unresolved',))
        axis = old.opcode
        boxes = core.children(box, axis + 1 if axis else 0)
        lo, hi = (visit(child, b) for child, b in zip(old.children, boxes, strict=True))
        return core.Node(axis=axis, lower=lo, upper=hi, size=1 + lo.size + hi.size)

    result = visit(source, box)
    print(root, dict(counts), 'unresolved', len(failures), failures[:3], flush=True)
    if failures:
        raise ValueError(f'{root}: {len(failures)} old leaves still contain uncertified boxes')
    return result


def sextic_text(node):
    if node.leaf and node.leaf[0] in ('axisTail', 'twoNorth', 'cube'):
        return '.' + node.leaf[0]
    if not node.leaf:
        return f'.split {node.axis} ({sextic_text(node.lower)}) ({sextic_text(node.upper)})'
    mode, kind, *args = node.leaf
    if kind == 'determinant':
        data = ''.join(f' ({q.numerator}/{q.denominator})' for q in args)
        return f'.determinant {str(mode == "disk").lower()}{data}'
    return certificate_text(node)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('paths', nargs='+')
    parser.add_argument('--source', type=Path, default=BATCHES)
    parser.add_argument('--output', type=Path, default=BATCHES)
    parser.add_argument('--replay-chains', type=int, default=2)
    parser.add_argument('--scout', action='store_true')
    args = parser.parse_args()
    require_numerical_paths('g6', 'root0', args.paths)
    for root in args.paths:
        source = read_quartic_tree(args.source, root)
        tree = sextic_tree(root, source, scout=args.scout)
        if not args.scout:
            print(root, write_delivery('g6', root, tree, args.output, certificate=sextic_text,
                replayer='SexticReuseReplay', cutoff=SOURCE_CUTOFF,
                generator='certificate_g6_reuse.py'), flush=True)
            module = f'g6_root0_{root}'
            for file in (args.output / module).glob('Replay*.lean'):
                revised, counts = transform(file.read_text(encoding='utf-8'), root)
                if counts:
                    file.write_text(revised, encoding='utf-8')
            if args.replay_chains != 2:
                extend_replay_chains(args.output / module, f'FivePointEnergy.Tasks.G6.Batches.{module}',
                                     keep=0, lanes=args.replay_chains)


if __name__ == '__main__':
    main()
