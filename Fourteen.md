# Fourteen separated points in an equilateral triangle

Fourteen points at mutual distances at least one require side length at
least four. Consequently fourteen closed unit disks with disjoint interiors
require side length at least 8 + 2√3. For the second statement inset the
three sides by one and divide lengths by two. Neither saturation nor corner
occupancy is required.

## Projection and the sixteen cells

If the side were shorter than four, enlarge it to four. All distances are
now strictly greater than one. In barycentric coordinates A,B,C scaled to
sum to four, squared distance is half the sum of squares of coordinate
differences. Some coordinate difference must exceed one in absolute value.
Indeed if all three absolute differences were at most one, the sum of the
two differences with like signs would have magnitude at most one as well.
Their squared sum bounds the sum of their squares.

Subdivide by the integer coordinate lines. Each cell has a lower corner K
in coordinate space, with each of its three coordinates ranging from Kᵢ to
Kᵢ+1. Assign boundary points to any incident cell. Projection separation
makes the assignment injective, leaving exactly two vacancies.

| Cell index | Lower corner K |
|---|---|
| 0 | 111 |
| 1, 2, 3 | 011, 101, 110 |
| 4, 5, 6 | 200, 020, 002 |
| 7, 8, 9, 10, 11, 12 | 210, 201, 021, 120, 102, 012 |
| 13, 14, 15 | 300, 030, 003 |

When the entries of K sum to three, assign the point weights X−K.
When they sum to two, assign weights K+(1,1,1)−X. Here X=(A,B,C).
Each weight triple is nonnegative and has sum one.

## A path inequality

Two neighboring cells have lower corners differing by a coordinate unit
vector. Label their link by this coordinate. If both cells are occupied,
the two weights of this label sum to more than one. This follows because
the other two coordinate intervals match exactly and the remaining
coordinate difference must exceed one.

On any simple path of occupied cells, add the link inequalities. Each
internal cell contributes at most one since its two links have distinct
labels. Thus the starting weight in the first link's label and finishing
weight in the last link's label sum to more than one. In particular an
occupied circuit is impossible.

There is also a useful upper bound. Suppose two same-type cells have lower
corners differing by eᵢ−eⱼ. In the sum-three case, write u,v for their
weights, in the order of that difference. Projection separation says
uᵢ>vᵢ or vⱼ>uⱼ. In either case uⱼ+vᵢ<1. For sum-two cells the roles of
i and j are interchanged because the coordinates subtract the weights.
The Lean proof uses these linear comparisons directly.

## The six possible pairs of vacancies

Each of the following circuits must be hit.

* 0,2,8,4,7,3
* 0,3,10,5,9,1
* 0,1,12,6,11,2
* 2,8,4,7,3,10,5,9,1,12,6,11

If 0 is vacant the second missing cell must be on the last circuit.
Coordinate permutations give representatives 1,4,7. Otherwise some
vacancy must hit two of the first three circuits, so rename it 1.
The other must hit the first circuit, leaving representatives 2,4,7.

| Vacancies | Occupied path | Contradictory endpoint sum |
|---|---|---|
| 0,4 or 0,7 | 2,11,6,12,1,9,5,10,3 | C at 2 plus B at 3 |
| 0,1 | 9,5,10,3,7,4,8,2,11,6,12 | C at 9 plus B at 12 |
| 1,4 or 1,7 | 9,5,10,3,0,2,11,6,12 | C at 9 plus B at 12 |

In each row the path gives a weight sum above one and the same-type bound
gives a sum below one. For the final pair 1,2 use two disjoint paths.

* 8,4,7,3,10,5,9 gives C at 8 plus C at 9 above one.
* 12,6,11 gives B at 12 plus A at 11 above one.

But the same-type pairs (8,11) and (9,12) give C at 8 plus A at 11 below
one and C at 9 plus B at 12 below one. Adding contradicts the two paths.
This eliminates every case.
