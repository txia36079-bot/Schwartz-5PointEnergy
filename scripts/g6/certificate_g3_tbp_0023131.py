#!/usr/bin/env python3
"""Cross-potential TBP-boundary certificate engine for G6 (g3, g5Flat, g6, g10Sharp).

Generates self-contained BatchComparison deliveries with per-batch `ShapeReplay.lean`
combining:
- RectangularExclusion (C2 tests 5..8)
- Upsilon inclusion (C3# for g10Sharp)
- LocalNormalForm.checkAnalyticCube (wider TBP chart cube)
- Regional.check (whole-box regional rules)
- TightPairMoments / TightFrameReplay / TightFlatFrame (first & second moments)
- GroupedOppositeBound (opposite-pair tangent bounds)
- checkShapeAll (perturbed TBP frame + quadratic normal form)
- checkDetAll (projected frame-determinant + quadratic normal form)
"""

from __future__ import annotations

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import isqrt
from pathlib import Path
import sys

# Ensure scripts/g6 is importable both in repo and standalone
HERE = Path(__file__).resolve().parent
for cand in (HERE, HERE.parent / "scripts" / "g6", Path("/content/Schwartz-5PointEnergy/scripts/g6")):
    if (cand / "shard_manifest.py").exists() and str(cand) not in sys.path:
        sys.path.insert(0, str(cand))

import certificate_g4_square_pyramid as core
from certificate_g4_disk_square_pyramid import disk_clip
from exact_subtrees import POTENTIALS
from shard_manifest import PROJECT, require_numerical_paths, shard_details

D, D2 = core.D, core.D2
GROUPS = (((0, 4), (2, 4)), ((1, 4), (3, 4)), ((0, 1), (0, 3), (1, 2), (2, 3)))
OPPOSITE = ((0, 2), (1, 3))
CUTOFFS = {
    "g3": Fraction(13, 8),
    "g5Flat": Fraction(3, 2),
    "g6": Fraction(43, 32),
    "g10Sharp": Fraction(39, 32),
}
RADII = {"g3": D // 20, "g5Flat": D // 40, "g6": D // 48, "g10Sharp": D // 72}
G5FLAT_SQUARE_CONTACTS = tuple(
    int(Fraction(t) * D) for t in ("3/2", "25/16", "13/8", "27/16", "7/4", "15/8", "2", "9/4")
)
UPSILON_SCALED = tuple(
    tuple(v * (D // 512) for v in row)
    for row in ((433, 498, 0, 0), (-16, 16, -464, -349), (-498, -400, -24, 24), (-16, 16, 349, 464))
)


def in_cube(pot: str, box) -> bool:
    radius = RADII[pot]
    lower = 577350 * D // 1_000_000
    upper = core.ceil_div(577351 * D, 1_000_000)
    local = (
        (D - radius, D + radius, 0, 0),
        (-radius, radius, -lower - radius, -upper + radius),
        (-D - radius, -D + radius, -radius, radius),
        (-radius, radius, upper - radius, lower + radius),
    )
    return all(l <= a <= z <= h and m <= c <= w <= n for (a, z, c, w), (l, h, m, n) in zip(box, local))


def in_upsilon(box) -> bool:
    return all(l <= a <= z <= h and m <= c <= w <= n for (a, z, c, w), (l, h, m, n) in zip(box, UPSILON_SCALED))


def tangent_cofactor(n: int, t: Fraction, u: Fraction) -> Fraction:
    acc = Fraction(1)
    for k in range(n):
        acc = u * acc + (k + 2) * (t ** (k + 1))
    return acc


def potential_cofactor(pot: str, t_int: int, u_frac: Fraction) -> Fraction:
    t = Fraction(t_int)
    if pot == "g3":
        return tangent_cofactor(1, t, u_frac)
    if pot == "g5Flat":
        return tangent_cofactor(3, t, u_frac)
    if pot == "g6":
        return tangent_cofactor(4, t, u_frac)
    if pot == "g10Sharp":
        return tangent_cofactor(8, t, u_frac) + 13 * tangent_cofactor(3, t, u_frac) + 68
    raise ValueError(pot)


def pair_slope(pot: str, b: int) -> Fraction:
    u = Fraction(b)
    if pot == "g3":
        return 3 * u**2
    if pot == "g5Flat":
        return 5 * u**4 - 25
    if pot == "g6":
        return 6 * u**5
    if pot == "g10Sharp":
        return 10 * u**9 + 65 * u**4 + 136 * u
    raise ValueError(pot)


def check_optimal_eta(pot: str, F: Fraction, R: Fraction, Z: Fraction, Q: Fraction, lo_ring: int, lo_cross: int) -> Fraction | None:
    if F <= 0:
        return None
    k1 = potential_cofactor(pot, 1, Fraction(lo_ring, D))
    k2 = potential_cofactor(pot, 2, Fraction(lo_cross, D))
    s0 = pair_slope(pot, 0)
    s1 = pair_slope(pot, 1)
    s2 = pair_slope(pot, 2)
    A = 4 * s0 + 8 * k2 * F
    if A <= 0:
        return None
    denom = 8 * k2 * R + 3 * s1 + 3 * k1 * (4 * Z - Q)
    if denom <= 0:
        return None
    grid = 1024
    eta_idx = max(1, int((grid * 12 * k1 * Z) // denom) + 1)
    if eta_idx > grid:
        return None
    eta = Fraction(eta_idx, grid)
    C = s1 + k1 * (4 * (1 - eta) * F - Q)
    if A * C <= (2 * s2) ** 2:
        return None
    L = k1 * (4 * (1 / eta - 1) * Z + Q) - s1
    D_val = 8 * k2 * R - 3 * max(Fraction(0), L)
    return eta if D_val > 0 else None


def shape_weights_general(pot: str, box, xyz, ds):
    if box[0][0] <= 0 or box[1][3] >= 0 or box[3][2] <= 0:
        return None
    ring = tuple(ds[core.PAIR_INDEX[i, j]] for i, j in combinations(core.RING, 2))
    lo_ring = min(d[0] for d in ring)
    lo_cross = min(ds[core.PAIR_INDEX[min(i, j), max(i, j)]][0] for i in (0, 2) for j in core.RING)
    if lo_ring * 2 < D or lo_cross * 2 < 3 * D:
        return None
    pole = ds[core.PAIR_INDEX[0, 2]]
    lower_r = (4 * D - pole[1]) // 4
    upper_r = core.ceil_div(4 * D - pole[0], 4)
    diff = xyz[0][0][0] - xyz[2][0][1]
    if lower_r <= 0 or diff <= 0:
        return None
    # Note: TightPairBounds.stereo uses outward rational bounds; subtract 2 ulps safety cushion on diff
    safe_diff = max(0, diff - 4)
    if safe_diff <= 0:
        return None
    axis_error = Fraction(2) - Fraction(2 * safe_diff, D + upper_r + 2)
    if axis_error >= 1:
        return None
    ring_err_int = 0
    for j, yl, yh in ((1, -core.SQRT_THIRD - 1, -core.SQRT_THIRD), (3, core.SQRT_THIRD, core.SQRT_THIRD + 1)):
        x0, x1, y0, y1 = box[j]
        dy = max(abs(y0 - yh), abs(y1 - yl))
        dx = max(abs(x0), abs(x1))
        norm = core.square(x0, x1)[0] + core.square(y0, y1)[0]
        ring_err_int += core.ceil_div(3 * D * (dy * dy + dx * dx), D2 + norm) + 2
    ring_err = Fraction(ring_err_int, D)
    prev_frame = Fraction(3, 2) * (1 - axis_error)
    if ring_err >= prev_frame:
        return None
    grid = 512
    guess = min(grid - 1, max(1, isqrt(int(grid * grid * ring_err // prev_frame))))
    best_F, best_phi = max(
        ((1 - Fraction(k, grid)) * prev_frame - (Fraction(grid, k) - 1) * ring_err, Fraction(k, grid))
        for k in (guess, min(grid - 1, guess + 1))
    )
    if best_F <= 0:
        return None
    axial_int = 0
    for j in core.RING:
        a = ds[core.PAIR_INDEX[0, j]]
        c = ds[core.PAIR_INDEX[min(2, j), max(2, j)]]
        axial_int += min(D, core.ceil_div(core.square(a[0] - c[1], a[1] - c[0])[1], 16 * lower_r) + 2)
    cent_int = min(
        sum(d[1] for d in ring) - 3 * D,
        sum(core.ceil_div(core.square(
            sum(xyz[i][k][0] for i in (1, 3)) + (D if k == 2 else 0),
            sum(xyz[i][k][1] for i in (1, 3)) + (D if k == 2 else 0))[1], D) + 2
            for k in range(3)),
    )
    eta = check_optimal_eta(pot, best_F, Fraction(lower_r, D), Fraction(axial_int, D), Fraction(cent_int, D), max(0, lo_ring - 2), max(0, lo_cross - 2))
    return (best_phi, eta) if eta is not None else None


def det_weights_general(pot: str, box, xyz, bases):
    if box[0][0] <= 0 or box[1][3] >= 0 or box[3][2] <= 0:
        return None
    ring = tuple(bases[core.PAIR_INDEX[i, j]] for i, j in combinations(core.RING, 2))
    lo_ring = min(lo for lo, _ in ring)
    lo_cross = min(bases[core.PAIR_INDEX[min(i, j), max(i, j)]][0] for i in (0, 2) for j in core.RING)
    if lo_ring * 2 < D or lo_cross * 2 < 3 * D:
        return None
    pole = bases[core.PAIR_INDEX[0, 2]]
    axis_lo = (4 * D - pole[1]) // 4
    axis_hi = core.ceil_div(4 * D - pole[0], 4)
    if axis_lo <= 4:
        return None
    differences = []
    axial = []
    for j in core.RING:
        left = bases[core.PAIR_INDEX[0, j]]
        right = bases[core.PAIR_INDEX[min(2, j), max(2, j)]]
        delta = left[0] - right[1], left[1] - right[0]
        differences.append(delta)
        axial.append(min(D, core.ceil_div(core.square(*delta)[1], 16 * axis_lo) + 2))
    determinant = 0
    for i, j in combinations(range(3), 2):
        prod_lo, prod_hi = core.product(differences[i], differences[j])
        axial_lo = prod_lo // (16 * (axis_lo if prod_lo < 0 else axis_hi)) - 2
        axial_hi = core.ceil_div(prod_hi, 16 * (axis_lo if prod_hi > 0 else axis_hi)) + 2
        lo, hi = bases[core.PAIR_INDEX[core.RING[i], core.RING[j]]]
        projected_lo = (lo - 2 * D) // 2 - axial_hi
        projected_hi = core.ceil_div(hi - 2 * D, 2) - axial_lo
        determinant += (D - axial[i]) * (D - axial[j]) - core.square(projected_lo, projected_hi)[1]
    if determinant <= 0:
        return None
    discriminant = max(0, 9 * D**2 - 4 * determinant)
    root = isqrt(discriminant)
    root += root**2 < discriminant
    frame_int = (3 * D - root) // 2 - 4
    if frame_int <= 0 or frame_int * 2 > 3 * D:
        return None
    cent_int = min(
        sum(hi for _, hi in ring) - 3 * D,
        sum(core.ceil_div(core.square(
            sum(xyz[i][k][0] for i in (1, 3)) + (D if k == 2 else 0),
            sum(xyz[i][k][1] for i in (1, 3)) + (D if k == 2 else 0))[1], D) + 2
            for k in range(3)),
    )
    F = Fraction(frame_int, D)
    eta = check_optimal_eta(pot, F, Fraction(axis_lo - 2, D), Fraction(sum(axial), D), Fraction(cent_int, D), max(0, lo_ring - 2), max(0, lo_cross - 2))
    return (F, eta) if eta is not None else None


def tree_for(pot: str, root: str):
    cutoff = int(CUTOFFS[pot] * D)
    original = POTENTIALS[pot.lower()]
    order = max(k for k, _ in original)
    coeffs = tuple((k, c * D ** (order - k)) for k, c in original)

    def value(t):
        return sum(c * t**k for k, c in coeffs)

    def slope(t):
        return sum(k * c * t ** (k - 1) for k, c in coeffs)

    target = 6 * value(2 * D) + 3 * value(D)
    abs_target = abs(target)

    def inspect(box):
        if any(a > b or c > d for a, b, c, d in box):
            return ("empty",), 0
        if pot == "g10Sharp" and in_upsilon(box):
            return ("upsilon",), 0
        if in_cube(pot, box):
            return ("cube",), 0
        norms, xyz = zip(*(core.stereo(r) for r in box))
        excluded = core.exclusion(box, norms)
        if excluded:
            if excluded.startswith("exclude"):
                return ("exclude", int(excluded[-1])), 0
            if excluded == "regional":
                return ("regional",), 0
        bases = tuple(core.north(box[i]) if j == 4 else core.planar(box[i], box[j]) for i, j in core.PAIRS)
        centroid = core.centroid_sq(xyz)
        first = 15 * D + centroid // D
        second = core.frame_second_lower(xyz, centroid)

        if pot == "g5Flat":
            first_contacts = {max(cutoff, t) for t in core.contact_centers(bases, first, 1)}
            margins = [
                (sum(value(core.clamp(t, iv)) - slope(t) * core.clamp(t, iv) for iv in bases) + slope(t) * first - target,
                 "firstMoment", t)
                for t in first_contacts
            ]
            for t in G5FLAT_SQUARE_CONTACTS:
                cs = [core.clamp(t, iv) for iv in bases]
                est = sum(map(value, cs)) + slope(t) * (second - sum(c * c for c in cs)) // (2 * t)
                margins.append((est - target, "secondMoment", t))
            m1, meth1, ct1 = max(margins)
            if m1 > 0:
                return (meth1, Fraction(ct1, D)), m1
            p_op, q_op = [tuple((a + c, b + d) for (a, b), (c, d) in zip(xyz[i], xyz[j])) for i, j in OPPOSITE]
            prods = [core.product(a, b) for a, b in zip(p_op[:2], q_op[:2])]
            low_h, high_h = (sum(z) for z in zip(*prods))
            pz_iv, qz_iv = p_op[2], q_op[2]
            m_mid, n_mid = sum(pz_iv) // 2, sum(qz_iv) // 2
            ts = (max(0, 2 * D + m_mid), max(0, 2 * D + n_mid), max(0, 2 * D + (m_mid * n_mid + low_h) // (2 * D)))
            sp, sq, sa = map(slope, ts)
            horiz = low_h if sa >= 0 else high_h
            const = sum(slope(0) * bases[core.PAIR_INDEX[pair]][1] for pair in OPPOSITE)
            for t, grp in zip(ts, GROUPS):
                const += sum(value(core.clamp(t, bases[core.PAIR_INDEX[pair]])) - slope(t) * core.clamp(t, bases[core.PAIR_INDEX[pair]]) for pair in grp)
            const += 4 * D * (sp + sq + 2 * sa) - target
            m2 = min(D * (const + 2 * sp * pz + 2 * sq * qz) + 2 * sa * (pz * qz + horiz) for pz in pz_iv for qz in qz_iv) // D
            if m2 > 0:
                return ("grouped", *(Fraction(t, D) for t in ts)), m2
            best_m = max(m1, m2)
        else:
            m1 = -abs_target
            w1 = ()
            for power, total in ((1, first), (2, second)):
                for t in core.contact_centers(bases, total, power):
                    r = tuple(core.clamp(t, iv) for iv in bases)
                    diff = total - sum(u**power for u in r)
                    term = (sum(k * c * t ** (k - 2) for k, c in coeffs) * diff // 2) if power == 2 else slope(t) * diff
                    est = sum(map(value, r)) + term - target
                    if est > m1:
                        m1 = est
                        w1 = ("firstMoment" if power == 1 else "secondMoment", Fraction(t, D))
            if m1 > 0:
                return w1, m1
            p_op, q_op = [tuple((a + c, b + d) for (a, b), (c, d) in zip(xyz[i], xyz[j])) for i, j in OPPOSITE]
            horiz = sum(core.product(a, b)[0] for a, b in zip(p_op[:2], q_op[:2]))
            pz_iv, qz_iv = p_op[2], q_op[2]
            midp, midq = sum(pz_iv) // 2, sum(qz_iv) // 2
            ts = tuple(max(0, t) for t in (2 * D + midp, 2 * D + midq, 2 * D + (midp * midq + horiz) // (2 * D)))
            slopes = tuple(slope(t) for t in ts)
            sp, sq, sa = slopes
            const = 4 * D * (sp + sq + 2 * sa) - target + sum(value(bases[core.PAIR_INDEX[pair]][0]) for pair in OPPOSITE)
            for t, s, grp in zip(ts, slopes, GROUPS):
                for pair in grp:
                    u = core.clamp(t, bases[core.PAIR_INDEX[pair]])
                    const += value(u) - s * u
            m2 = min(D * (const + 2 * sp * x + 2 * sq * y) + 2 * sa * (x * y + horiz) for x in pz_iv for y in qz_iv) // D
            if m2 > 0:
                return ("grouped", *(Fraction(t, D) for t in ts)), m2
            best_m = max(m1, m2)

        if sw := shape_weights_general(pot, box, xyz, bases):
            return ("shape", *sw), 0
        if dw := det_weights_general(pot, box, xyz, bases):
            return ("determinant", *dw), 0
        return (), best_m

    @lru_cache(maxsize=24000)
    def analyze(box):
        b = core.clip(disk_clip(box))
        return b, inspect(b)

    def visit(box, result, depth=0):
        clipped, (leaf, _) = result
        if leaf:
            plain, _ = inspect(core.clip(box))
            return core.Node(("plain", *plain) if plain else ("disk", *leaf))
        if depth > 56:
            raise ValueError(f"Unresolved box at depth {depth}: {box}")
        widths = tuple(r[k + 1] - r[k] for r in clipped for k in (0, 2))
        maximum = max(widths)
        options = []
        for axis, width in enumerate(widths):
            if 8 * width < maximum or width < 2:
                continue
            kids = tuple((child, analyze(child)) for child in core.children(box, axis))
            scores = [a[1][1] for _, a in kids]
            closed = sum(bool(a[1][0]) for _, a in kids)
            score = 1600 * D * min(scores) + 200 * D * sum(scores) + 100 * abs_target * width + 160 * abs_target * D * closed
            options.append((score, -axis, kids))
        _, neg_axis, branches = max(options)
        lo, hi = (visit(c, a, depth + 1) for c, a in branches)
        return core.Node(axis=max(0, -neg_axis - 1), lower=lo, upper=hi, size=1 + lo.size + hi.size)

    axis, *others = core.scaled_box(shard_details(pot, "root0", root)["replay_bounds"])
    initial = ((axis[0], min(axis[1], cutoff), *axis[2:]), *others)
    return visit(initial, analyze(initial))


def certificate_text(node):
    if not node.leaf:
        return f".split {node.axis} ({certificate_text(node.lower)}) ({certificate_text(node.upper)})"
    mode, rule, *args = node.leaf
    disk = "true" if mode == "disk" else "false"
    params = "".join(f" ({v.numerator}/{v.denominator})" if isinstance(v, Fraction) else f" {v}" for v in args)
    return f".leaf {disk} (.{rule}{params})"


def leaf_rules(node):
    if node.leaf:
        yield tuple(node.leaf[:2])
    else:
        yield from leaf_rules(node.lower)
        yield from leaf_rules(node.upper)


import json
import textwrap


def path_text(path) -> str:
    return "[" + ", ".join(f"({a}, {'true' if u else 'false'})" for a, u in path) + "]"


def wrap_lean_module(imports: list[str], gen_comment: str, ns: str, body: str, public: bool = True) -> str:
    header = "module\n\n" + "\n".join(imports) + f"\n\n{gen_comment}\n\n"
    if public:
        header += "@[expose] public section\n\n"
    return (
        header
        + f"namespace {ns}\n\n"
        + "open FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6\n\n"
        + body
        + f"\nend {ns}\n"
    )


def partition_tree(pot: str, tree, threshold: int = 41):
    chunks = []

    def visit(node, path):
        if node.size <= threshold:
            name = f"part{len(chunks)}"
            text = f"theorem {name} : StrictOnBlock .{pot} (boxAt {path_text(path)}) :=\n"
            body = f"sound _ ({certificate_text(node)})"
            text += textwrap.fill(body, width=110, initial_indent="  ", subsequent_indent="    ")
            chunks.append((node.size, text + "\n    (by decide +kernel)\n"))
            return name
        l = visit(node.lower, path + ((node.axis, False),))
        r = visit(node.upper, path + ((node.axis, True),))
        return f"(PairBatches.BinaryMomentReplay.strictOnBlock_of_split (b := boxAt {path_text(path)}) {node.axis} {l} {r})"

    return chunks, visit(tree, ())


def write_tbp_delivery(
    pot: str,
    root: str,
    tree,
    target: Path,
    lean_template: str,
    script_rel: str,
    threshold: int = 41,
    per_module: int = 350,
    lanes: int = 3,
) -> tuple[int, int]:
    mod = f"{pot}_root0_{root}"
    ns = f"FivePointEnergy.Tasks.G6.Batches.{mod}"
    gen_comment = f"/-! Generated by `{script_rel}`. -/"
    folder = target / mod
    folder.mkdir(parents=True, exist_ok=True)

    (folder / "ShapeReplay.lean").write_text(
        lean_template.replace("__NAMESPACE__", ns), encoding="utf-8"
    )

    chunks, expression = partition_tree(pot, tree, threshold)
    path_list = list(map(int, root))
    cutoff = f"{CUTOFFS[pot].numerator}/{CUTOFFS[pot].denominator}"

    if pot == "g5Flat":
        tail_import = "public import FivePointEnergy.Tasks.G6.PairBatches.BelowReplay"
        checked_def = f"def checkedRoot : Block := PairBatches.BelowReplay.checkedRoot shardRoot ({cutoff})\n"
        tail_glue = (
            f"private theorem rootComparison : StrictOnBlock .g5Flat shardRoot :=\n"
            f"  PairBatches.BelowReplay.full_root_sound (cutoff := {cutoff})\n"
            f"    (fun q h => PairTangent.energy_g5Flat_gt_of_x q\n"
            f"      (by simpa only [Rat.cast_div, Rat.cast_ofNat] using h)) checkedComparison\n\n"
        )
    else:
        tail_import = "public import FivePointEnergy.Tasks.G6.PairBatches.SecondMomentReplay"
        checked_def = f"def checkedRoot : Block := PairBatches.SecondMomentReplay.checkedRoot shardRoot ({cutoff})\n"
        tail_glue = (
            f"private theorem rootComparison : StrictOnBlock .{pot} shardRoot :=\n"
            f"  PairBatches.SecondMomentReplay.full_root_sound (cutoff := {cutoff})\n"
            f"    (fun q h => SecondMomentTail.energy_{pot}_gt_of_x q\n"
            f"      (by simpa only [Rat.cast_div, Rat.cast_ofNat] using h)) checkedComparison\n\n"
        )

    (folder / "Base.lean").write_text(
        wrap_lean_module(
            [f"public import {ns}.ShapeReplay", tail_import],
            gen_comment,
            ns,
            f"def rootPath : List (Fin 4) := {path_list}\n"
            "def shardRoot : Block := (preliminaryPartition.leafBlock initial rootPath).getD initial\n"
            "theorem leaf_decoded : preliminaryPartition.leafBlock initial rootPath = some shardRoot := rfl\n"
            + checked_def
            + "def boxAt := PairBatches.BinaryMomentReplay.subBox checkedRoot\n",
        ),
        encoding="utf-8",
    )

    replay_modules = []
    first = count = 0
    for end, (size, _) in enumerate(chunks, 1):
        count += size
        if count < per_module and end < len(chunks):
            continue
        name = f"Replay{len(replay_modules):02}"
        imports = [f"public import {ns}.Base"]
        if len(replay_modules) >= lanes:
            imports.append(f"public import {ns}.{replay_modules[-lanes]}")
        replay_modules.append(name)
        (folder / f"{name}.lean").write_text(
            wrap_lean_module(
                imports,
                gen_comment,
                ns,
                "open ShapeReplay\n\nset_option Elab.async false\n"
                "set_option maxRecDepth 12000\nset_option maxHeartbeats 0\n\n"
                + "\n".join(text for _, text in chunks[first:end]),
            ),
            encoding="utf-8",
        )
        first, count = end, 0

    (folder / "Data.lean").write_text(
        wrap_lean_module(
            [f"public import {ns}.Base", *(f"import {ns}.{name}" for name in replay_modules[-lanes:])],
            gen_comment,
            ns,
            "set_option maxRecDepth 30000 in\nset_option maxHeartbeats 15000000 in\n"
            f"private theorem checkedComparison : StrictOnBlock .{pot} checkedRoot :=\n"
            + textwrap.fill(
                expression,
                width=112,
                initial_indent="  ",
                subsequent_indent="    ",
                break_long_words=False,
                break_on_hyphens=False,
            )
            + "\n\n"
            + tail_glue
            + f"theorem comparison : BatchComparison .{pot} initial [rootPath] := by\n"
            "  intro path h\n  simp only [List.mem_singleton] at h\n  subst path\n"
            "  exact ⟨shardRoot, leaf_decoded, rootComparison⟩\n",
        ),
        encoding="utf-8",
    )

    region = "A" if root.startswith("0") else "B−"
    (target / f"{mod}.lean").write_text(
        wrap_lean_module(
            ["public import FivePointEnergy.Tasks.G6.Batch", f"import {ns}.Data"],
            gen_comment,
            ns,
            f"/-- Strict potential comparison on retained {region} TBP-boundary root {root}. -/\n"
            f"public theorem proof : BatchComparison .{pot} initial [{path_list}] := comparison\n",
            public=False,
        ),
        encoding="utf-8",
    )

    (target / f"{mod}.json").write_text(
        json.dumps(
            {"kind": "energy", "paths": [root], "leaf_counts": [(tree.size + 1) // 2]},
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )
    return len(chunks), len(replay_modules)


TARGET_POT = 'g3'
TARGET_ROOT = '0023131'
EMBEDDED_SHAPE_REPLAY = "module\n\npublic import FivePointEnergy.Tasks.G6.FrameDeterminantBounds\npublic import FivePointEnergy.Tasks.G6.LocalNormalForm.ShapeBox\nimport all FivePointEnergy.Tasks.G6.LocalNormalForm\nimport all FivePointEnergy.Tasks.G6.LocalNormalForm.Reference\nimport all FivePointEnergy.Tasks.G6.LocalNormalForm.ShapeBox\npublic import FivePointEnergy.Tasks.G6.GroupedOppositeBound\npublic import FivePointEnergy.Tasks.G6.TightFlatFrame\npublic import FivePointEnergy.Tasks.G6.TightFrameReplay\nimport all FivePointEnergy.Tasks.G6.TightFrameReplay\npublic import FivePointEnergy.Tasks.G6.DiskClip\npublic import FivePointEnergy.Tasks.G6.PairBatches.BinaryMomentReplay\npublic import FivePointEnergy.Tasks.G6.RectangularExclusion\npublic import FivePointEnergy.Tasks.G6.Regional\npublic import FivePointEnergy.Tasks.G6.Task_G6_2.Upsilon\nimport Mathlib.Tactic.Linarith\nimport Mathlib.Tactic.NormNum\nimport Mathlib.Tactic.Positivity\nimport Mathlib.Tactic.Ring\n\n/-! Cross-potential closed-box replay combining grouped moments, disk clipping,\ncompeting-region exclusion, local analytic cubes, perturbed TBP frames, and\nprojected frame-determinant bounds. -/\n\nopen scoped InnerProductSpace\n\n@[expose] public section\n\nnamespace __NAMESPACE__.ShapeReplay\n\nopen FivePointEnergy.G6 FivePointEnergy.TaskStatements.G6\nopen FivePointEnergy.Tasks.G6\nopen FivePointEnergy.Tasks.G6.LocalNormalForm\nopen FivePointEnergy.Tasks.G6.PairBatches\n\ndef ratTangentCofactor : ℕ → ℚ → ℚ → ℚ\n  | 0, _, _ => 1\n  | n + 1, t, u => u * ratTangentCofactor n t u + ((n : ℚ) + 2) * t ^ (n + 1)\n\nprivate theorem ratTangentCofactor_cast (n : ℕ) (t u : ℚ) :\n    (ratTangentCofactor n t u : ℝ) = tangentCofactor n t u := by\n  induction n with\n  | zero => simp [ratTangentCofactor, tangentCofactor]\n  | succ n ih =>\n    simp [ratTangentCofactor, tangentCofactor, ih]\n\ndef ratPotentialCofactor (p : PotentialId) (t u : ℚ) : ℚ :=\n  match p with\n  | .g3 => ratTangentCofactor 1 t u\n  | .g4 => ratTangentCofactor 2 t u\n  | .g5Flat => ratTangentCofactor 3 t u\n  | .g6 => ratTangentCofactor 4 t u\n  | .g10Sharp => ratTangentCofactor 8 t u + 13 * ratTangentCofactor 3 t u + 68\n  | .g10SharpSharp => ratTangentCofactor 8 t u + 28 * ratTangentCofactor 3 t u + 102\n\nprivate theorem ratPotentialCofactor_cast (p : PotentialId) (t u : ℚ) :\n    (ratPotentialCofactor p t u : ℝ) = potentialCofactor p t u := by\n  cases p <;> simp [ratPotentialCofactor, potentialCofactor, ratTangentCofactor_cast]\n\ndef ratSlope (p : PotentialId) (b : ℚ) : ℚ :=\n  match p with\n  | .g3 => 3 * b ^ 2\n  | .g4 => 4 * b ^ 3\n  | .g5Flat => 5 * b ^ 4 - 25\n  | .g6 => 6 * b ^ 5\n  | .g10Sharp => 10 * b ^ 9 + 65 * b ^ 4 + 136 * b\n  | .g10SharpSharp => 10 * b ^ 9 + 140 * b ^ 4 + 204 * b\n\nprivate theorem ratSlope_cast (p : PotentialId) (b : ℚ) :\n    (ratSlope p b : ℝ) = PairTangent.slope p b := by\n  cases p <;> simp [ratSlope, PairTangent.slope]\n\ndef quadCoeffs (p : PotentialId) (b : Block) (F η : ℚ) : ℚ × ℚ × ℚ :=\n  let r := ringLower b\n  let c := crossLower b\n  let k₁ := ratPotentialCofactor p 1 r\n  let k₂ := ratPotentialCofactor p 2 c\n  let Q := ringCentroidUpper b\n  let Z := axialUpper b\n  let s₀ := ratSlope p 0\n  let s₁ := ratSlope p 1\n  (4 * s₀ + 8 * k₂ * F,\n   s₁ + k₁ * (4 * (1 - η) * F - Q),\n   8 * k₂ * (halfLengthSqBounds b).1 - 3 * max 0 (k₁ * (4 * (η⁻¹ - 1) * Z + Q) - s₁))\n\nprivate theorem quadCoeffs_cast (p : PotentialId) (b : Block) (F η : ℚ) :\n    let c := quadCoeffs p b F η\n    (c.1 : ℝ) = shapeA p (crossLower b) F ∧\n    (c.2.1 : ℝ) = shapeC p (ringLower b) F (ringCentroidUpper b) η ∧\n    (c.2.2 : ℝ) = shapeD p (ringLower b) (crossLower b) (halfLengthSqBounds b).1\n      (axialUpper b) (ringCentroidUpper b) η := by\n  dsimp only [quadCoeffs]\n  refine ⟨?_, ?_, ?_⟩\n  · simp [shapeA, ratPotentialCofactor_cast, ratSlope_cast]\n  · simp [shapeC, ratPotentialCofactor_cast, ratSlope_cast]\n  · simp [shapeD, ratPotentialCofactor_cast, ratSlope_cast]\n\nprivate theorem no_zero_shape_all (p : PotentialId) {b : Block} {x : Configuration}\n    (hx : Contains b x) (hd : parametersOf x ∈ p.domain)\n    (hs₀ : 0 < (b 0).xlo) (hs₁ : (b 1).yhi < 0) (hs₃ : 0 < (b 3).ylo)\n    {s : PoleAxis (point x 0) (point x 2)} {w : E3} {d : ℝ}\n    (hc : point x 1 + point x 3 + point x 4 = w + d • s.direction) :\n    ‖s.midpoint‖ ≠ 0 ∨ ‖w‖ ≠ 0 ∨ dotSquareSum (point x 1) (point x 3) (point x 4) s.direction ≠ 0 := by\n  have hdΩ := Task_G6_4.domain_subset_omegaStar p hd\n  obtain ⟨_, _, _, _, _, _, _, hz⟩ := hdΩ\n  have hpar := from_cubeCoordinates (show (x 0).2 = 0 from hz)\n  have hsigns : 0 < cubeCoordinates x 0 ∧ cubeCoordinates x 2 < 0 ∧ 0 < cubeCoordinates x 6 :=\n    ⟨(Rat.cast_pos.mpr hs₀).trans_le (hx 0).1,\n      (hx 1).2.2.2.trans_lt (Rat.cast_lt_zero.mpr hs₁),\n      (Rat.cast_pos.mpr hs₃).trans_le (hx 3).2.2.1⟩\n  have hc₀ := @eq_center_of_zero_shape (cubeCoordinates x) hsigns\n  rw [hpar] at hc₀\n  by_contra! he\n  have hp := hc₀ hc he.1 he.2.1 he.2.2\n  exact outside_local_of_domain p hd ⟨tbpCenter, fun _ => by simp, by simpa only [hp] using hpar⟩\n\ndef checkShapeAll (p : PotentialId) (b : Block) (φ η : ℚ) : Bool :=\n  let F := boxFrame b φ\n  let c := quadCoeffs p b F η\n  let s₂ := ratSlope p 2\n  decide (0 < (b 0).xlo ∧ (b 1).yhi < 0 ∧ 0 < (b 3).ylo ∧\n    0 < (halfLengthSqBounds b).1 ∧ 0 < referenceAxisGap b ∧\n    0 < φ ∧ φ ≤ 1 ∧ 0 < η ∧ η ≤ 1 ∧ 0 ≤ ringLower b ∧ 0 ≤ crossLower b ∧\n    0 < c.1 ∧ 0 < c.2.2 ∧ (2 * s₂) ^ 2 < c.1 * c.2.1)\n\ntheorem checkShapeAll_sound {p : PotentialId} {b : Block} {φ η : ℚ}\n    (h : checkShapeAll p b φ η = true) : StrictOnBlock p b := by\n  obtain ⟨h₀,h₁,h₃,hR,hgap,hφ,hφ₁,hη,hη₁,hr,hc,hA,hD,hAC⟩ := of_decide_eq_true h\n  intro x hx hd\n  have ha := point_unit x 0\n  have hb := point_unit x 2\n  have hne : point x 0 ≠ point x 2 := by\n    intro heq\n    have hp := (base_mem hx 0 2).2\n    have hbase : base (point x 0) (point x 2) = 4 := by\n      rw [← heq, base, real_inner_self_eq_norm_sq, ha]; norm_num\n    rw [hbase] at hp\n    have hh : (0 : ℝ) < (halfLengthSqBounds b).1 := Rat.cast_pos.mpr hR\n    simp only [halfLengthSqBounds, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat] at hh\n    linarith only [hp, hh]\n  let s := PoleAxis.ofUnit ha hb hne\n  let v := point x 1 + point x 3 + point x 4\n  let d := ⟪v, s.direction⟫_ℝ\n  let w := v - d • s.direction\n  have hcen := centroid_decomposition v s.direction s.direction_unit\n  have hE := referenceAxisError_sound (s := s) hx hgap.le (halfLengthSq_mem hx s).2\n  have hM := referenceRingError_sound hx\n  have hnorth : point x 4 = (northPole : E3) := rfl\n  have hframe (u : E3) (hu : ⟪u, s.direction⟫_ℝ = 0) :\n      (boxFrame b φ : ℝ) * ‖u‖ ^ 2 ≤ dotSquareSum (point x 1) (point x 3) (point x 4) u := by\n    rw [hnorth]\n    have hzero : ‖(northPole : E3) - northPole‖ ^ 2 = 0 := by rw [sub_self, norm_zero, zero_pow (by decide)]\n    have hm : ‖point x 1 - (tbp 1 : E3)‖ ^ 2 + ‖point x 3 - (tbp 3 : E3)‖ ^ 2 +\n        ‖(northPole : E3) - northPole‖ ^ 2 ≤ (referenceRingError b : ℝ) := by\n      rw [hzero, add_zero]; exact hM\n    have hu' : ⟪s.direction, u⟫_ℝ = 0 := by simpa only [real_inner_comm s.direction u] using hu\n    have hf := ring_frame_of_perturbation tbp_reference.frame (η := (φ : ℝ))\n      (Rat.cast_pos.mpr hφ) (by exact_mod_cast hφ₁) hE hm u hu'\n    simpa only [boxFrame, Rat.cast_sub, Rat.cast_one, Rat.cast_mul, Rat.cast_div,\n      Rat.cast_ofNat, Rat.cast_inv] using hf\n  have hsh : ShapeBounds s (point x 1) (point x 3) (point x 4) w d\n      (ringLower b) (crossLower b) (boxFrame b φ) (halfLengthSqBounds b).1 (axialUpper b)\n      (ringCentroidUpper b) η :=\n    ⟨⟨point_unit _ _,point_unit _ _,point_unit _ _⟩, hcen.1, hcen.2, hframe,\n      (halfLengthSq_mem hx s).1, axial_le hx s hR, ringCentroid_le hx,\n      Rat.cast_nonneg.mpr hr, ringLower_sound hx, Rat.cast_nonneg.mpr hc,\n      crossLower_sound hx, Rat.cast_pos.mpr hη, by exact_mod_cast hη₁⟩\n  obtain ⟨hA', hC', hD'⟩ := quadCoeffs_cast p b (boxFrame b φ) η\n  have hlA : 0 < shapeA p (crossLower b) (boxFrame b φ) := hA' ▸ Rat.cast_pos.mpr hA\n  have hlD : 0 < shapeD p (ringLower b) (crossLower b) (halfLengthSqBounds b).1\n      (axialUpper b) (ringCentroidUpper b) η := hD' ▸ Rat.cast_pos.mpr hD\n  have hs2 : ((ratSlope p 2 : ℚ) : ℝ) = PairTangent.slope p 2 := by simpa using ratSlope_cast p 2\n  have hlAC : (2 * PairTangent.slope p 2) ^ 2 <\n      shapeA p (crossLower b) (boxFrame b φ) *\n        shapeC p (ringLower b) (boxFrame b φ) (ringCentroidUpper b) η := by\n    rw [← hA', ← hC', ← hs2]\n    exact_mod_cast hAC\n  have hlt := groupedEnergy_gt p hsh hlA hlD hlAC (no_zero_shape_all p hx hd h₀ h₁ h₃ hcen.1)\n  change energy p.potential tbp < energy p.potential (avatar (parametersOf x))\n  rw [energy_eq_groupedEnergy p (avatar (parametersOf x))]\n  exact hlt\n\ndef checkDetAll (p : PotentialId) (b : Block) (f η : ℚ) : Bool :=\n  let c := quadCoeffs p b f η\n  let s₂ := ratSlope p 2\n  decide (0 < (b 0).xlo ∧ (b 1).yhi < 0 ∧ 0 < (b 3).ylo ∧\n    0 < (halfLengthSqBounds b).1 ∧ 0 < η ∧ η ≤ 1 ∧ 0 ≤ ringLower b ∧ 0 ≤ crossLower b ∧\n    f ≤ 3/2 ∧ f * (3 - f) ≤ FrameDeterminantBounds.lower b ∧\n    0 < c.1 ∧ 0 < c.2.2 ∧ (2 * s₂) ^ 2 < c.1 * c.2.1)\n\ntheorem checkDetAll_sound {p : PotentialId} {b : Block} {f η : ℚ}\n    (h : checkDetAll p b f η = true) : StrictOnBlock p b := by\n  obtain ⟨h₀,h₁,h₃,hR,hη,hη₁,hr,hc,hf,hdet,hA,hD,hAC⟩ := of_decide_eq_true h\n  intro x hx hd\n  have ha := point_unit x 0\n  have hb := point_unit x 2\n  have hne : point x 0 ≠ point x 2 := by\n    intro heq\n    have hp := (base_mem hx 0 2).2\n    have hbase : base (point x 0) (point x 2) = 4 := by\n      rw [← heq, base, real_inner_self_eq_norm_sq, ha]; norm_num\n    rw [hbase] at hp\n    have hR' := Rat.cast_pos (K := ℝ).mpr hR\n    simp only [halfLengthSqBounds, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat] at hR'\n    linarith only [hp, hR']\n  let s := PoleAxis.ofUnit ha hb hne\n  let v := point x 1 + point x 3 + point x 4\n  let d := ⟪v, s.direction⟫_ℝ\n  let w := v - d • s.direction\n  have hcen := centroid_decomposition v s.direction s.direction_unit\n  have hsh : ShapeBounds s (point x 1) (point x 3) (point x 4) w d\n      (ringLower b) (crossLower b) f (halfLengthSqBounds b).1 (axialUpper b)\n      (ringCentroidUpper b) η :=\n    ⟨⟨point_unit _ _,point_unit _ _,point_unit _ _⟩, hcen.1, hcen.2,\n      FrameDeterminantBounds.frame_le hx s hR f hf hdet, (halfLengthSq_mem hx s).1,\n      axial_le hx s hR, ringCentroid_le hx, Rat.cast_nonneg.mpr hr, ringLower_sound hx,\n      Rat.cast_nonneg.mpr hc, crossLower_sound hx, Rat.cast_pos.mpr hη, by exact_mod_cast hη₁⟩\n  obtain ⟨hA', hC', hD'⟩ := quadCoeffs_cast p b f η\n  have hlA : 0 < shapeA p (crossLower b) f := hA' ▸ Rat.cast_pos.mpr hA\n  have hlD : 0 < shapeD p (ringLower b) (crossLower b) (halfLengthSqBounds b).1\n      (axialUpper b) (ringCentroidUpper b) η := hD' ▸ Rat.cast_pos.mpr hD\n  have hs2 : ((ratSlope p 2 : ℚ) : ℝ) = PairTangent.slope p 2 := by simpa using ratSlope_cast p 2\n  have hlAC : (2 * PairTangent.slope p 2) ^ 2 <\n      shapeA p (crossLower b) f * shapeC p (ringLower b) f (ringCentroidUpper b) η := by\n    rw [← hA', ← hC', ← hs2]\n    exact_mod_cast hAC\n  have hlt := groupedEnergy_gt p hsh hlA hlD hlAC (no_zero_shape_all p hx hd h₀ h₁ h₃ hcen.1)\n  change energy p.potential tbp < energy p.potential (avatar (parametersOf x))\n  rw [energy_eq_groupedEnergy p (avatar (parametersOf x))]\n  exact hlt\n\ninductive Bound\n  | exclude (code : ℕ)\n  | upsilon\n  | empty\n  | cube\n  | regional\n  | firstMoment (contact : ℚ)\n  | secondMoment (contact : ℚ)\n  | grouped (p q adjacent : ℚ)\n  | shape (φ η : ℚ)\n  | determinant (f η : ℚ)\n\ndef Bound.check (p : PotentialId) (b : Block) : Bound → Bool\n  | .exclude k => RectangularExclusion.check k b\n  | .upsilon => match p with\n    | .g10Sharp => inUpsilon b\n    | _ => false\n  | .empty => TightFrameReplay.empty b\n  | .cube => LocalNormalForm.checkAnalyticCube p b\n  | .regional => Regional.check p b\n  | .firstMoment t => TightPairMoments.checkAt .first p b t\n  | .secondMoment t => match p with\n    | .g5Flat => TightFlatFrame.check b t\n    | _ => TightFrameReplay.checkAt p b t\n  | .grouped n₁ n₂ adj => GroupedOppositeBound.check p b n₁ n₂ adj\n  | .shape φ η => checkShapeAll p b φ η\n  | .determinant f η => checkDetAll p b f η\n\nprivate theorem bound_sound {p : PotentialId} (b : Block) (c : Bound) (h : c.check p b = true) :\n    StrictOnBlock p b := by\n  cases c with\n  | exclude => exact RectangularExclusion.sound h\n  | upsilon =>\n    cases p\n    case g10Sharp =>\n      intro x hx hdom\n      exact (hdom.2 (.inr (Task_G6_2.Upsilon.upsilonInclusion_sound b x h hx hdom.1))).elim\n    all_goals exact absurd h Bool.false_ne_true\n  | empty => exact TightFrameReplay.empty_sound h\n  | cube => exact LocalNormalForm.checkAnalyticCube_sound h\n  | regional => exact Regional.sound p h\n  | firstMoment => exact TightPairMoments.soundAt .first p h\n  | secondMoment =>\n    cases p\n    case g5Flat => exact TightFlatFrame.sound h\n    all_goals exact TightFrameReplay.soundAt _ h\n  | grouped => exact GroupedOppositeBound.sound p h\n  | shape => exact checkShapeAll_sound h\n  | determinant => exact checkDetAll_sound h\n\ninductive Certificate\n  | split (axis : Fin 7) (lower upper : Certificate)\n  | leaf (disk : Bool) (bound : Bound)\n\ndef check (p : PotentialId) (b : Block) : Certificate → Bool\n  | .split a l r => check p (BinaryMomentReplay.child b a false) l &&\n      check p (BinaryMomentReplay.child b a true) r\n  | .leaf disk c => c.check p (OmegaClip.clip (if disk then DiskClip.clip b else b))\n\ntheorem sound {p : PotentialId} (b : Block) (c : Certificate) (h : check p b c = true) :\n    StrictOnBlock p b := by\n  induction c generalizing b with\n  | split a l r ihl ihr =>\n    simp only [check, Bool.and_eq_true] at h\n    exact BinaryMomentReplay.strictOnBlock_of_split a (ihl _ h.1) (ihr _ h.2)\n  | leaf disk c =>\n    cases disk\n    · exact OmegaClip.strictOnBlock (bound_sound _ _ h)\n    · exact DiskClip.strictOnBlock (OmegaClip.strictOnBlock (bound_sound _ _ h))\n\nend __NAMESPACE__.ShapeReplay\n"


def _cli_main() -> None:
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--output", type=Path, default=PROJECT / "FivePointEnergy/Tasks/G6/Batches")
    ap.add_argument("--lanes", type=int, default=4)
    args = ap.parse_args()
    require_numerical_paths(TARGET_POT, "root0", [TARGET_ROOT])
    tree = tree_for(TARGET_POT, TARGET_ROOT)
    counts = dict(Counter(leaf_rules(tree)))
    cm = write_tbp_delivery(
        TARGET_POT,
        TARGET_ROOT,
        tree,
        args.output,
        EMBEDDED_SHAPE_REPLAY,
        f"scripts/g6/certificate_{TARGET_POT}_tbp_{TARGET_ROOT}.py",
        lanes=args.lanes,
    )
    print(TARGET_ROOT, (tree.size + 1) // 2, counts, cm, flush=True)


if __name__ == "__main__":
    _cli_main()
