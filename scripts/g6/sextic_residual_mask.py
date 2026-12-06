"""Use the degree-six global tangent residual on selected certificate edges."""
from ast import literal_eval
from collections import Counter
from fractions import Fraction
import re

import certificate_g4_square_pyramid as core
from shard_manifest import shard_details
from certificate_g4_disk_square_pyramid import disk_clip
from certificate_grouped_moment_below import GROUPS, OPPOSITE

D = core.D
CHUNK = re.compile(r'\(boxAt (\[[^\]]*\])\) :=\s+sound _ (.*?)\s+\(by decide \+kernel\)', re.S)
SEXTIC_REPLAY = 'FivePointEnergy.Tasks.G6.SexticMaskedReplay'

def verified_mask(box, tp, tq, ta):
    """Propose residual shortcuts with a positive directed-rounding margin."""
    mask = 0
    residual = 0
    slopes = tuple(6 * t**5 for t in (tp, tq, ta))
    for t, slope, group in zip((tp, tq, ta), slopes, GROUPS, strict=True):
        for i, j in group:
            lo, hi = core.north(box[i]) if j == 4 else core.planar(box[i], box[j])
            u = core.clamp(t, (lo, hi))
            if u != t:
                mask |= 1 << (5*i+j)
            residual += u**6 - slope*u
    for i, j in OPPOSITE:
        lo = core.planar(box[i], box[j])[0]
        if lo > 0:
            mask |= 1 << (5*i+j)
            residual += lo**6

    if mask.bit_count() >= 10:
        return None
    xyz = [core.stereo(rect)[1] for rect in box]
    p, q = [tuple((a+c, b+d) for (a, b), (c, d) in zip(xyz[i], xyz[j]))
            for i, j in OPPOSITE]
    horizontal = sum(core.product(a, b)[0] for a, b in zip(p[:2], q[:2]))
    sp, sq, sa = slopes
    if all(D*(residual + sp*(4*D+2*x) + sq*(4*D+2*y)) +
           sa*(8*D**2 + 2*(x*y+horizontal)) > 387*D**7
           for x in p[2] for y in q[2]):
        return mask
    return None


def transform(body, root):
    """Preserve each theorem and split while selecting eligible residual shortcuts."""
    axis,*other=core.scaled_box(shard_details('g6','root0',root)['replay_bounds'])
    initial=((axis[0],min(axis[1],3*D//2),*axis[2:]),*other)
    token = re.compile(r'\.split\s+(\d+)|\.leaf\s+(true|false)\s+\(\.grouped\s*\(([^()]*)\)\s*\(([^()]*)\)\s*\(([^()]*)\)\)|\.(axisTail|twoNorth|cube|determinant|leaf)\b')
    counts=Counter()

    def convert(match):
        address, expression=match.groups()
        box=initial
        for axis,side in literal_eval(address.replace('true','True').replace('false','False')):
            box=tuple(core.children(box,axis + 1 if axis else 0))[side]
        tokens=iter(token.finditer(expression))
        replacements=[]
        def visit(box):
            t=next(tokens)
            if t[1] is not None:
                for child in core.children(box, int(t[1])+1 if int(t[1]) else 0):
                    visit(child)
            elif t[2]:
                b=core.clip(disk_clip(box) if t[2]=='true' else box)
                contacts=tuple(Fraction(t[k].replace(' ', '')) * D for k in (3, 4, 5))
                if any(c.denominator != 1 for c in contacts):
                    return
                mask = verified_mask(b, *(int(c) for c in contacts))
                if mask is not None:
                    counts[mask.bit_count()] += 1
                    replacements.append((t.start(), t.end(),
                                         f'.masked {t[2]} {mask} ({t[3]}) ({t[4]}) ({t[5]})'))
        visit(box)
        assert next(tokens,None) is None
        for a,b,code in reversed(replacements):
            expression=expression[:a]+code+expression[b:]
        return match.group(0).replace(match[2],expression,1)

    body=CHUNK.sub(convert,body)
    if counts:
        body=body.replace('open SexticReuseReplay','open SexticMaskedReplay')
        body=body.replace('public import ', f'public import {SEXTIC_REPLAY}\npublic import ',1)
    return body,counts
