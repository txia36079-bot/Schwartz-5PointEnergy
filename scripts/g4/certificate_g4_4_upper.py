#!/usr/bin/env python3
"""Generate the G4-4 upper exponent certificate, or the lower one with --lower.

Run from any directory with Python 3. The generated Lean modules independently
check all power enclosures, vertex bounds, and closed subdivisions.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from decimal import Decimal, ROUND_FLOOR, localcontext
from fractions import Fraction as Q
from functools import cache
from itertools import product
from pathlib import Path


SCALE = 1 << 48
LEAVES_PER_BATCH = 96
BITS = (False, True)
ROOT = Path(__file__).resolve().parents[2]
MODULE = "FivePointEnergy.Tasks.G4.Task_G4_4.UpperExponent"
OUTPUT = ROOT.joinpath(*MODULE.split("."))
NAMESPACE = MODULE + ".Certificate"


@dataclass(frozen=True)
class Box:
    lo: Q
    hi: Q
    x: Q
    y: Q
    side: Q

    def bisect(self):
        mid = (self.lo + self.hi) / 2
        return (Box(self.lo, mid, self.x, self.y, self.side),
                Box(mid, self.hi, self.x, self.y, self.side))

    def quarter(self):
        half = self.side / 2
        return tuple(Box(self.lo, self.hi, self.x + i * half, self.y + j * half, half)
                     for i, j in product(BITS, repeat=2))

    def corners(self):
        for s, x, y in product((self.lo, self.hi), (self.x, self.x + self.side),
                               (self.y, self.y + self.side)):
            yield (s, min(x, y), max(x, y))

    def margin(self):
        return (self.hi - self.lo) ** 2 / 512 + self.side ** 2


@dataclass(frozen=True)
class Node:
    box: Box
    children: tuple = ()

    @property
    def leaves(self):
        return sum(child.leaves for child in self.children) if self.children else 1

    def split(self):
        return "bisect" if len(self.children) == 2 else "quarter"


@cache
def enclosure(base, exponent):
    n, d = exponent.as_integer_ratio()
    p, q = base.as_integer_ratio()
    with localcontext() as ctx:
        ctx.prec = 75
        approx = (Decimal(p) / q) ** (Decimal(n) / d)
        lo = int((approx * SCALE).to_integral_value(rounding=ROUND_FLOOR))
    hi = lo + 1
    scaled = p ** n * SCALE ** d
    den = q ** n
    if not (0 <= lo and lo ** d * den <= scaled <= hi ** d * den):
        raise ArithmeticError(f"Invalid enclosure for {base}^{exponent}")
    return lo, hi


def opposite(x):
    return (1 + x ** 2) ** 2 / (16 * x ** 2)


def pole(x):
    return (1 + x ** 2) / 4


@cache
def vertex(s, x, y):
    cross = (1 + x ** 2) * (1 + y ** 2) / (4 * (x ** 2 + y ** 2))
    bases = (opposite(x), opposite(y), pole(x), pole(y), cross, Q(1, 2), Q(1, 3), Q(1, 4))
    keys = tuple((base, s / 2) for base in bases)
    bounds = [enclosure(*key) for key in keys]
    weights = (1, 1, 2, 2, 4, -6, -3, -1)
    lower = sum(w * (lo if w > 0 else hi) for w, (lo, hi) in zip(weights, bounds))
    return keys, lower


def partition(box, depth=0):
    if all(Q(vertex(*point)[1], SCALE) > box.margin() for point in box.corners()):
        return Node(box)
    if depth >= 30:
        raise ArithmeticError(f"Uncertified box at depth {depth}: {box}")
    children = box.quarter() if 16 * box.side > box.hi - box.lo else box.bisect()
    return Node(box, tuple(partition(child, depth + 1) for child in children))


def rational(value):
    if value.denominator == 1:
        return str(value.numerator)
    return f"{value.numerator} / {value.denominator}"


def array(rows):
    return "#[\n" + ",\n".join("  ⟨" + ", ".join(row) + "⟩" for row in rows) + "\n]"


def positions(node):
    if node.split() == "bisect":
        return (("false",), ("true",))
    return tuple(tuple(str(bit).lower() for bit in pair) for pair in product(BITS, repeat=2))


class Quadrant:
    def __init__(self, name, leaves_per_batch):
        self.name = name
        self.leaves_per_batch = leaves_per_batch
        self.blocks = []
        self.batch_count = 0

    def emit(self, node, box_expr):
        if node.leaves > self.leaves_per_batch:
            children = [self.emit(child, f"({box_expr}).{node.split()} {' '.join(args)}")
                        for child, args in zip(node.children, positions(node))]
            return f"(PositiveOn.{node.split()} {' '.join(children)})"

        name = f"batch{self.batch_count}"
        self.batch_count += 1
        powers = {}
        vertices = {}

        def emit_tree(branch, indent):
            if branch.children:
                children = [emit_tree(child, indent + "  ") for child in branch.children]
                return f"(.{branch.split()}\n" + "\n".join(indent + "  " + c for c in children) + ")"
            indices = []
            for point in branch.box.corners():
                if point not in vertices:
                    keys, value = vertex(*point)
                    ids = tuple(powers.setdefault(key, len(powers)) for key in keys)
                    vertices[point] = (len(vertices), ids, value)
                indices.append(str(vertices[point][0]))
            return "(.leaf #[" + ", ".join(indices) + "])"

        tree = emit_tree(node, "  ")
        power_rows = array([(rational(q), rational(u), *map(str, enclosure(q, u)))
                            for q, u in powers])
        vertex_rows = array([(*map(rational, point), *map(str, ids), str(value))
                             for point, (_, ids, value) in vertices.items()])
        self.blocks.append(
            f"-- {node.leaves} leaves, {len(vertices)} vertices, {len(powers)} power enclosures.\n"
            f"private def {name}Box : Box := {box_expr}\n\n"
            f"private def {name}Powers : Array PowerRow := {power_rows}\n\n"
            f"private def {name}Vertices : Array VertexRow := {vertex_rows}\n\n"
            f"private def {name}Tree : Tree :=\n  {tree}\n\n"
            f"set_option maxHeartbeats 5000000 in\n"
            f"set_option maxRecDepth 8192 in\n"
            f"private theorem {name} : PositiveOn {name}Box :=\n"
            f"  sound (powers := {name}Powers) (vertices := {name}Vertices) (tree := {name}Tree)\n"
            f"    (by decide +kernel)\n"
        )
        return name

    def write(self, node, box_expr, output, namespace, imports, opens=""):
        proof = self.emit(node, box_expr)
        code = (
            "module\n\n"
            f"public import {imports}\n\n"
            "/-! Generated by `scripts/g4/certificate_g4_4_upper.py`. -/\n\n"
            "public section\n\n"
            f"namespace {namespace}.{self.name}\n\n"
            + opens
            + "\n".join(self.blocks) + "\n"
            f"theorem verified : PositiveOn ({box_expr}) :=\n  {proof}\n\n"
            f"end {namespace}.{self.name}\n"
        )
        (output / f"{self.name}.lean").write_text(code, encoding="utf-8")
        print(f"{self.name}: {node.leaves} leaves in {self.batch_count} batches")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--lower", action="store_true", help="certify [13, 57/4]")
    args = parser.parse_args()
    lo, hi = (Q(13), Q(57, 4)) if args.lower else (Q(59, 4), Q(15))
    root = Box(lo, hi, Q(43, 64), Q(43, 64), Q(21, 64))
    names = ("LowerLeft", "UpperLeft", "LowerRight", "UpperRight")
    if args.lower:
        lower_module = MODULE.removesuffix("UpperExponent") + "LowerExponent"
        output = ROOT.joinpath(*lower_module.split("."))
        namespace = lower_module + ".CertificateData"
        imports = lower_module + ".Root"
        opens = f"open {NAMESPACE}\nopen {lower_module} (lowerRoot)\n\n"
        root_name = "lowerRoot"
        leaves_per_batch = 48
    else:
        output, namespace, imports, opens = OUTPUT, NAMESPACE, MODULE + ".Checker", ""
        root_name = "root"
        leaves_per_batch = LEAVES_PER_BATCH
    for name, box, bits in zip(names, root.quarter(), product(BITS, repeat=2)):
        # The lower slice proves the reflected lower-right quadrant in Lean.
        if args.lower and name == "LowerRight":
            continue
        quadrant = Quadrant(name, leaves_per_batch)
        box_args = " ".join(str(bit).lower() for bit in bits)
        quadrant.write(partition(box), f"{root_name}.quarter {box_args}",
                       output, namespace, imports, opens)
    print(f"{vertex.cache_info().currsize} sampled vertices; "
          f"{enclosure.cache_info().currsize} distinct exact enclosures generated")


if __name__ == "__main__":
    main()
