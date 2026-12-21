"""Exact counterexample to counting vacancies using only shared-edge separation.

Coordinates are in the 60-degree lattice basis.  This is NOT a packing:
some cells touching only at a vertex have centres at distance below one.
"""
import sys
if not __debug__:
    raise RuntimeError("Run with python3 -IBS so assertions are enabled")
if sys.argv[1:] not in ([], ["--control"]):
    raise SystemExit("Usage: forest_obstruction.py [--control]")

from fractions import Fraction as Q
from itertools import combinations
from collections import Counter

vertices = {(i,j) for i in range(9) for j in range(9-i)}
up = {(i,j) for i,j in vertices if i+j < 8}
down = set(sorted((i,j) for i,j in vertices
                  if i+j < 7 and i%2 == j%2 == 0)[:8])

def cell(i,j,d):
    return {(i+d,j+d),(i+1,j),(i,j+1)}

def centre(face):
    x,y = map(sum,zip(*face))
    return Q(x,3),Q(y,3)

def distance2(a,b):
    u,v = a[0]-b[0],a[1]-b[1]
    return u*u + u*v + v*v

U = [cell(i,j,0) for i,j in sorted(up)]
D = [cell(i,j,1) for i,j in sorted(down)]
F = U+D
assert set.union(*F) == vertices
assert len(F)+1 == len(vertices) == 45
assert max(Counter(v for f in F for v in f).values()) == 4
# Every adjacency component is either a three-edge star or an isolated cell.
assert all(sum(len(f & g)==2 for g in U)==3 for f in D)
assert all(sum(len(f & g)==2 for g in D)<=1 for f in U)

def position(f):
    if "--control" in sys.argv:
        return centre(f)
    if f in U:
        for g in D:
            if len(f & g)==2:
                a, = f-g
                return tuple((17*v+sum(t))/Q(20) for v,t in zip(a,zip(*f)))
    return centre(f)

adj = [distance2(position(f),position(g))
       for f,g in combinations(F,2) if len(f & g)==2]
assert len(adj)==24 and min(adj)>1
assert any(distance2(position(f),position(g))<1
           for f,g in combinations(F,2) if len(f & g)==1)
print(len(vertices),len(F),len(adj),min(adj))

# Remove a bridge if an end has both a unique face and a unique apex.
# The remaining nonempty family contradicts the necessary mixed_leaf condition.
from collections import Counter
E = [((i, next(iter(f-g))), (j, next(iter(g-f))))
     for i,f in enumerate(F) for j,g in enumerate(F) if i < j and len(f & g) == 2]
while True:
    counts = Counter(v for pair in E for end in pair for v in end)
    core = [p for p in E if all(any(counts[v] > 1 for v in end) for end in p)]
    if len(core) == len(E):
        break
    E = core
assert len(E) == 20
print("Bridges remaining after mixed peeling:", len(E))
