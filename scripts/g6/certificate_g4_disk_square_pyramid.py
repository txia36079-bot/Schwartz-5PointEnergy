#!/usr/bin/env python3
"""Generate the quartic comparison certificate for retained A root 0133120."""

import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import isqrt
from pathlib import Path

import certificate_g4_square_pyramid as core
from shard_manifest import PROJECT, shard_details


ROOT = "0133120"
MODULE = f"g4_root0_{ROOT}"
D = core.D
GRID_UNIT = D // 256
omega_clip = core.clip


def radial_grid(q, *, upper=False):
    root = GRID_UNIT * isqrt(max(q, 0) // GRID_UNIT**2)
    return root + GRID_UNIT if upper and root * root < q else root


def disk_clip(box):
    """Match DiskClip.clip on the same dyadic grid as the source boxes."""
    axis, *others = omega_clip(box)
    cap = min(axis[1], 3 * D // 2)
    lower = axis[0]
    result = []
    for xlo, xhi, ylo, yhi in others:
        x2 = max(0, xlo, -xhi)**2
        y2 = max(0, ylo, -yhi)**2
        lower = max(lower, radial_grid(x2 + y2))
        xmax = radial_grid(cap**2 - y2, upper=True)
        ymax = radial_grid(cap**2 - x2, upper=True)
        result.append((max(xlo, -xmax), min(xhi, xmax), max(ylo, -ymax), min(yhi, ymax)))
    return ((lower, *axis[1:]), *result)


def determinant_weights(box, xyz, bases, *, degree=4):
    if box[0][0] <= 0 or box[1][3] >= 0 or box[3][2] <= 0:
        return None
    ring = tuple(bases[core.PAIR_INDEX[i, j]] for i, j in combinations(core.RING, 2))
    ring_lo = min(lo for lo, _ in ring)
    cross_lo = min(bases[core.PAIR_INDEX[min(i, j), max(i, j)]][0] for i in (0, 2) for j in core.RING)
    if ring_lo * 2 < D or cross_lo * 2 < 3 * D:
        return None

    pole = bases[core.PAIR_INDEX[0, 2]]
    axis_lo = (4 * D - pole[1]) // 4
    axis_hi = core.ceil_div(4 * D - pole[0], 4)
    if axis_lo <= 0:
        return None

    differences = []
    axial = []
    for j in core.RING:
        left = bases[core.PAIR_INDEX[0, j]]
        right = bases[core.PAIR_INDEX[min(2, j), max(2, j)]]
        delta = left[0] - right[1], left[1] - right[0]
        differences.append(delta)
        axial.append(min(D, core.ceil_div(core.square(*delta)[1], 16 * axis_lo)))

    determinant = 0
    for i, j in combinations(range(3), 2):
        prod_lo, prod_hi = core.product(differences[i], differences[j])
        axial_lo = prod_lo // (16 * (axis_lo if prod_lo < 0 else axis_hi))
        axial_hi = core.ceil_div(prod_hi, 16 * (axis_lo if prod_hi > 0 else axis_hi))
        lo, hi = bases[core.PAIR_INDEX[core.RING[i], core.RING[j]]]
        projected_lo = (lo - 2 * D) // 2 - axial_hi
        projected_hi = core.ceil_div(hi - 2 * D, 2) - axial_lo
        determinant += (D - axial[i]) * (D - axial[j]) - core.square(projected_lo, projected_hi)[1]
    if determinant <= 0:
        return None

    discriminant = max(0, 9 * D**2 - 4 * determinant)
    root = isqrt(discriminant)
    root += root**2 < discriminant
    frame = (3 * D - root) // 2
    if frame <= 0:
        return None

    centroid = min(
        sum(hi for _, hi in ring) - 3 * D,
        sum(core.ceil_div(core.square(
            sum(xyz[i][k][0] for i in (1, 3)) + (D if k == 2 else 0),
            sum(xyz[i][k][1] for i in (1, 3)) + (D if k == 2 else 0))[1], D)
            for k in range(3)),
    )
    def cofactor(t, lower):
        return sum((i + 1) * (t * D)**i * lower**(degree - 2 - i) for i in range(degree - 1))

    k1 = cofactor(1, ring_lo)
    k2 = cofactor(2, cross_lo)
    grid = 64
    total_axial = sum(axial)
    denominator = 8 * k2 * axis_lo + 3 * degree * D**(degree - 1) + 3 * k1 * (4 * total_axial - centroid)
    if denominator <= 0:
        return None
    weight = grid * 12 * k1 * total_axial // denominator + 1
    if weight > grid:
        return None
    a = 8 * k2 * frame
    c = degree * D**(degree - 1) * grid + k1 * (4 * (grid - weight) * frame - grid * centroid)
    if a * c > (degree * 2**degree)**2 * grid * D**(2 * (degree - 1)):
        return Fraction(frame, D), Fraction(weight, grid)
    return None


def analyze(box):
    if any(a > c or d > e for a, c, d, e in box):
        return ("empty",), 0
    norms, xyz = zip(*(core.stereo(r) for r in box))
    if op := core.exclusion(box, norms):
        return (op,), 0
    bases = tuple(core.north(box[i]) if j == 4 else core.planar(box[i], box[j]) for i, j in core.PAIRS)
    margin, witness = core.moment_margin(bases, xyz)
    if margin > 0:
        return witness, margin
    grouped = core.square_margin(xyz, bases)
    if grouped > 0:
        return ("squarePyramid",), grouped
    if weights := core.shape_weights(box, xyz, bases):
        return ("shape", *weights), 0
    if weights := determinant_weights(box, xyz, bases):
        return ("determinant", *weights), 0
    return (), max(margin, grouped)


def tree_for(root):
    @lru_cache(maxsize=24000)
    def analyze_disk(raw):
        clipped = omega_clip(disk_clip(raw))
        return clipped, analyze(clipped)

    def visit(box, analyzed, depth):
        clipped, (leaf, _) = analyzed
        if leaf:
            plain, _ = analyze(omega_clip(box))
            return core.Node(("plain", *plain) if plain else ("disk", *leaf))
        if depth >= 56:
            raise ValueError(f"Unresolved at depth {depth}: {box}")
        widths = tuple(r[2*k+1] - r[2*k] for r in clipped for k in range(2))
        widest = max(widths)
        choices = []
        for axis, width in enumerate(widths):
            if 8 * width < widest or width < 2:
                continue
            kids = tuple((r, analyze_disk(r)) for r in core.children(box, axis))
            strengths = [result[1][1] for _, result in kids]
            score = 1600 * D * min(strengths) + 200 * D * sum(strengths) + 96 * core.TBP * width
            choices.append((score, -axis, kids))
        _, neg_axis, kids = max(choices)
        lo, hi = (visit(child, result, depth + 1) for child, result in kids)
        return core.Node(axis=max(0, -neg_axis - 1), lower=lo, upper=hi, size=1 + lo.size + hi.size)

    return visit(root, analyze_disk(root), 0)


def certificate_text(node):
    if node.leaf:
        mode, rule, *args = node.leaf
        values = "".join(f" ({q.numerator}/{q.denominator})" for q in args)
        if rule == "determinant":
            clipped = "true" if mode == "disk" else "false"
            return f".determinant {clipped}{values}"
        return f".{mode} (.{rule}{values})"
    lo = certificate_text(node.lower)
    hi = certificate_text(node.upper)
    return f".split {node.axis} ({lo}) ({hi})"


def tally(node):
    if node.leaf:
        yield tuple(node.leaf[:2])
    else:
        yield from tally(node.lower)
        yield from tally(node.upper)


def set_replay_imports(folder):
    """Keep three bounded import chains for the expensive kernel checks."""
    paths = sorted(folder.glob("Replay*.lean"))
    base = f"public import {core.NAMESPACE}.Base\n"
    for i, path in enumerate(paths):
        original = path.read_text(encoding="utf-8")
        body = "".join(line for line in original.splitlines(keepends=True)
                       if not line.startswith(f"public import {core.NAMESPACE}.Replay"))
        if i >= 3:
            body = body.replace(base, base + f"public import {core.NAMESPACE}.{paths[i-3].stem}\n", 1)
        body = body.replace("open QuarticShapeReplay\n", "open QuarticFrameReplay\n")
        if body != original:
            path.write_text(body, encoding="utf-8")
    data = folder / "Data.lean"
    body = "".join(line for line in data.read_text(encoding="utf-8").splitlines(keepends=True)
                   if not line.startswith(f"import {core.NAMESPACE}.Replay"))
    imports = "".join(f"import {core.NAMESPACE}.{path.stem}\n" for path in paths[-3:])
    data.write_text(body.replace(base, base + imports, 1), encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=PROJECT / "FivePointEnergy/Tasks/G6/Batches")
    args = parser.parse_args()

    core.ROOT = ROOT
    core.MODULE = MODULE
    core.NAMESPACE = f"FivePointEnergy.Tasks.G6.Batches.{MODULE}"
    core.REPLAY = "FivePointEnergy.Tasks.G6.QuarticFrameReplay"
    core.GENERATED = "/-! Generated by `scripts/g6/certificate_g4_disk_square_pyramid.py`. -/"
    core.certificate_text = certificate_text

    root = core.scaled_box(shard_details("g4", "root0", ROOT)["replay_bounds"])
    tree = tree_for(root)
    chunks, modules = core.write_delivery(tree, args.output, 41, 350)
    set_replay_imports(args.output / MODULE)
    entry = args.output / f"{MODULE}.lean"
    body = entry.read_text(encoding="utf-8")
    entry.write_text(body.replace("retained A root 0133131", f"retained A root {ROOT}"), encoding="utf-8")

    print(ROOT, tree.size, dict(Counter(tally(tree))), f"{chunks} chunks, {modules} replay modules")


if __name__ == "__main__":
    main()
