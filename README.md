# `wp-erdos-oler-conjecture.R1.H3` — Clean-Room LTS Lean 4 Reduction & Core Formalization

Author: David S. Edgeley (ORCID: 0009-0005-9120-0802). License: MIT.
Standalone clean-room formalization and verification bundle based on G. Wang, J. Yue and X. Zeng, arXiv:2612.21789v1 (Dec 2026).

---

## Least counterexample and translated windows

[LeastFailure](core/LeastFailure.lean) selects one least failing index and a convergent
critical sequence at that index. At **every finite scale**, write the three
oblique coordinates as u, v, w with sum L. For any thresholds a+b+c=1,
at least k+1 labels satisfy u<a or v<b or w<c. [StripCount](core/StripCount.lean)
also handles a+b+c=k−j for smaller j ≥ 2, giving T(k)−T(j)+1 labels.
The proof uses the translated-window idea from [@zxcipo753, #286895](https://github.com/lefttosolve2/open-math-agents/pull/286895)
directly on real packings. Strict membership need not persist in the limit.

[SiblingBridge](core/SiblingBridge.lean) checks the nine-circle obligation of
[@zxcipo753, #289059](https://github.com/lefttosolve2/open-math-agents/pull/289059)
and reduces the other to k ≥ 6. Credit to that author for the earlier
five-circle argument and shared coordinate lemmas. Neither pending PR is imported.

[SupportSpread](core/SupportSpread.lean) preserves a supporting triple
along a subsequence. When its span is tight the first-order variation
is nonnegative. [StripGap](core/StripGap.lean) forces a projected gap
greater than one under the smaller-case bound and the wall hypotheses.
The distinct-gap count requires a full wall and total loss below one.

[Mixed](core/Mixed.lean) proves that every nonempty family of bridges has
an endpoint with both a unique face and a unique opposite lattice vertex.
The exact check in forest_obstruction.py leaves 20 bridges after peeling,
so this particular 44-cell example fails the new test. Exclusion of all
possible families remains open.

## Testing every shorter drawing

[FoldWork](core/FoldWork.lean) compares each critical packing with an
arbitrary drawing of its marked graph. The drawing must keep marked
wall incidences and have marked edge lengths at most one. Its labels
may even coincide. The peak condition gives a global linear inequality
against every such drawing and a sign constraint on the limiting
velocity field. Both tests are included in SpreadForestTest and MotionCase.

[FoldCut](core/FoldCut.lean) applies the inequality to translating a subset.
In any chosen direction, a site with positive projection from the centroid
has a path of marked contacts with nondecreasing projections to a marked
wall whose tangent is not parallel to the direction.

## Sparse vacancies and wall motion

Write D = k−1 and let V count vacant lattice sites in a one-vacancy
limit with off-grid points. [AxisPin](core/AxisPin.lean) proves that

- D > 2(V+1) forces the first-order shortening c to vanish.
- D > 8(V+1) pins the velocities of all occupied lattice sites outside
  at most 3(2V+3)² exceptional positions.

[SixBounce](core/SixBounce.lean) uses the six-leg circuit of
[jrobert1430-cyber, §2 case 3](https://github.com/jrobert1430-cyber/erdos-oler-monovacancy-rigidity/blob/b55cccfc178e05928d2b2ba572b0911517a4a878/paper/main.tex).
[AxisBudget](core/AxisBudget.lean) counts the residues obstructed by
vacancies, and [CleanResidue](core/CleanResidue.lean) handles the additive
projection equations on the others. Off-grid motion and higher-order
shortening remain possible under these tests.

[Torque](core/Torque.lean) gives a balanced pair of triples at a tight
subset. [GapBarrier](core/GapBarrier.lean) forces high contacts on
compressed walls with small lifts. [ContestedSeam](core/ContestedSeam.lean)
constrains faces whose nearest lattice vertices are contested.

## Simultaneous first-order tests

[SpreadForest](core/SpreadForest.lean) carries a single velocity sequence
through every proper subset test. For each angular speed ω, apply I+sωJ
where J is a quarter turn and s is the scale. This preserves separation
and gives the rotated first-order velocities in [TurnSupport](core/TurnSupport.lean).
[Angular](core/Angular.lean) reduces a finite cover of the angular speeds
by affine inequalities to one constant witness or two opposing slopes.

[MixedOrder](core/MixedOrder.lean) orders bridges with distinct face and
apex assignments. [DeepLimit](core/DeepLimit.lean) gives the strict
deficit bounds 1/40 and, in the short-wall case, 1/72 under the stated
smaller-case assumptions. These allow deficits tending to zero.

The additional conditional route requires exclusion of SpreadForestTest
at every size. This remains open.

## Conditional root replay

The original equality is still open in this development. The final
ConditionalRoot unit in [replay.py](replay.py) checks five routes to that
exact equality. Four require, respectively, SixExceptions, or exclusion
of all configurations of type VacancyTest, ForestTest or SpreadForestTest.
The fifth, [MotionCases](core/MotionCases.lean), separates dense vacancies
from sparse vacancies. Both branches remain open.

For D ≥ 8V+12, [Confinement](core/Confinement.lean) gives a nonzero
velocity field with zero first-order shortening. At most 3(2V+3)²
on-grid labels move. Every moving grid label has a vacancy within
4V+6 in each of the two lattice coordinates. [ReflectPin](core/ReflectPin.lean)
proves this even at the boundary by transporting a positive projection
through up to three reflected rows. The other branch requires D < 8V+12.

The replay uses pinned
[H1](https://github.com/lefttosolve2/open-math-agents/pull/269695)
and [H2](https://github.com/lefttosolve2/open-math-agents/pull/179719)
and the original R1 implication. The conjecture declaration is excluded.
The target type is read from the pinned statement, and the compiled unit
audits all three resulting theorems.

## Face adjacency

[FaceForest](core/FaceForest.lean) assigns boundary sites to upward
triangles. Each shared side consumes strictly more than one unit of
combined opposite barycentric weight. [CellForest](core/CellForest.lean)
counts each weight at most once. [OccupiedForest](core/OccupiedForest.lean)
then gives fewer shared sides than faces for every nonempty subfamily.

This test alone cannot close the problem. Run
`python3 -IBS forest_obstruction.py` to check a 44-face family on 45 vertices
that passes all 24 shared-side distance checks but fails separation for a
pair meeting only at a vertex. The `--control` variant moves all centres
to face centroids and must fail the shared-side test.

## What remains for closure

[ForestLimit](core/ForestLimit.lean) carries the strict shared-edge count
into the limiting configuration. [CornerPair](core/CornerPair.lean) uses
additional constraints between cells that meet at a vertex. In a patch
with all 36 upward faces and the ten possible even-indexed downward
faces, at most seven of the latter can be occupied. This excludes the
entire eight-downward-face example family below as actual packings.

[WallDescent](core/WallDescent.lean) shows that an elevated site in a
critical wall strip has a unit neighbour strictly closer to the wall.
Two longer consecutive-site links must therefore enclose a site on the
wall. [MassShortfall](core/MassShortfall.lean) bounds the side deficit
in both the triangular and reflected cases. These estimates still allow
deficits approaching zero.

[MixedAll](core/MixedAll.lean) derives distance and contact restrictions
from paired cuts using signed area and displacement. The requisite cut
data and placement hypotheses have yet to be proved in general.

At criticality each raised wall site below height 1/4 has two unit links (TwoSupports). MixedBanks and MixedRouting reduce the developed-cut argument to incidence and sector hypotheses. Their existence in general remains open.

## Extremal packings and contacts

[Extremal](core/Extremal.lean) contains the strengthened version of
[the R3 reduction](https://github.com/lefttosolve2/open-math-agents/pull/329006).
It proves the cases of five, nine and [fourteen circles](Fourteen.md). The remaining cases start at
k ≥ 6. Earlier modules still use the original R3 names and numbering.
The newer version lives in the nested namespace `Extremal`.

At normalized side length k − 1 − 1/n, hold the three corners fixed and
maximize the sum of squared distances from the centroid. Every nonzero
velocity satisfying the linearized inequalities at all active walls and
unit contacts must strictly decrease that sum to first order. Otherwise
a sufficiently short step would improve it by strict convexity.

[ActiveRank](core/ActiveRank.lean) tests velocities supported on any
subset of the unpinned centres. The linear map of active constraints is
injective since a nonzero kernel vector and its negative cannot both
decrease the objective. Hence a subset of size s has at least 2s active
wall incidences and incident unit contacts in total. A contact internal
to the subset counts just once.

[ExtremalBridge](core/ExtremalBridge.lean) proves the full triangular
number bound using the Oler proof and requires only the contact-constrained
exclusion. [ContactAssembly](core/ContactAssembly.lean) combines this
with the [wall loss bounds](core/WallDeficit.lean). For each fixed k,
one unbounded set of denominators suffices for both container shapes.
Constructing the required assemblies remains open.

[StaticLimit](core/StaticLimit.lean) gives another route. For each fixed k,
a counterexample would yield a single finite configuration at side k − 1.
Along a subsequence, the same walls and pairs stay in contact. These
marked contacts count toward the rank bound and impose equalities on
the limiting velocity. Contacts that appear only at the limit impose
inequalities. The normalized rate of change of the side can be zero.
Excluding all such configurations would suffice, but remains open.

[Component](core/Component.lean) gives additional wall constraints on
components without contacts to pinned vertices. [ContactDeveloped](core/ContactDeveloped.lean)
carries the extremal hypotheses into the two developed mesh cases.

## Twenty points and larger configurations

[Twenty](core/Twenty.lean) shows why the fourteen-point projection
argument alone cannot settle the next case. Twenty explicit barycentric
triples pass every coordinate separation test after rescaling to side five.
One pair fails Euclidean separation, so this is only a counterexample to
the proposed method.

[Radial](core/Radial.lean) proves that a strict extremum at side below
five has a unit-contact path of at most eight steps from each site to
a pin or wall. Each step gains at least one unit of squared radius.
[MarkedWalls](core/MarkedWalls.lean) bounds the number of recurrent
contacts on each side by k − 1 via injectivity of the floor function
on the arclength coordinates.

[RadialSharp](core/RadialSharp.lean) improves the path bound to five steps
when all three corners are pinned. An induced tree on s interior unpinned
sites has at least s + 1 outgoing contacts.

[TriVel](core/TriVel.lean) uses projections along the three lattice
directions. On the triangular grid with one noncorner site deleted,
the wall, pin and unit-contact constraints force every velocity and the
normalized side deficit to vanish. This includes boundary vacancies.

[GridCount](core/GridCount.lean), [LatticeMap](core/LatticeMap.lean) and
[OffGrid](core/OffGrid.lean) connect this calculation to the limit test.
If all labels were grid sites, separation and counting would leave exactly
one vacancy. The three pinned corners force it away from the corners.
The projected velocities then vanish, contradicting normalization. Hence
at least one limiting site is off the grid, for every k ≥ 6.

[RadialLimit](core/RadialLimit.lean) preserves the outward step at the
limit using only recurring contacts, even when a site newly hits a wall.

[Noncrystal](core/Noncrystal.lean) removes the bounds on lattice indices.
[Propagation](core/Propagation.lean) and [LatticeCommon](core/LatticeCommon.lean)
show that two distinct lattice neighbours at unit distance from a site
force the site onto the lattice. On a wall, [one such neighbour suffices](core/WallLattice.lean).
[Islands](core/Islands.lean) defines the set of all off-lattice labels
and excludes them from the three corners.

## Remaining off-lattice configurations

[Residual](core/Residual.lean) proves that a failure of R1.H3 would
produce a limiting configuration with **at least three off-lattice sites**.
Each has at most one marked wall or lattice-neighbour constraint in total.
The rank bound then forces at least as many marked internal contacts as
off-lattice sites. Iteratively deleting vertices of degree below two leaves
a nonempty subset of at least three sites, each with two or more contacts
inside the subset. Only contacts recurring before the limit count.

The proof combines [external row counting](core/ExternalRows.lean),
[the geometric bound](core/IslandCount.lean) and [finite pruning](core/ThreeOff.lean).
The remaining obligation is to exclude DefectTest for all k ≥ 6. The
reduction gives necessary conditions and does not establish that such
configurations can occur.

## Counting vacant lattice sites

[VacantGrid](core/VacantGrid.lean) shows that s off-lattice centres leave at
most s + 1 vacant grid sites. [Cells](core/Cells.lean) defines elementary
triangles. [Tip](core/Tip.lean) and [CellExtrema](core/CellExtrema.lean)
control the number of incident triangles at a unique coordinate extremum.

[GridNear](core/GridNear.lean) places each off-grid site in an elementary
triangle. Every vertex is strictly within one unit, and no second site
can share the triangle. Thus [VacancyFaces](core/VacancyFaces.lean)
assigns distinct triangles with vacant vertices. [SmallCells](core/SmallCells.lean)
shows that up to six vacancies support at most two fewer triangles than
vacancies if any triangle is present. [SixSites](core/SixSites.lean)
therefore excludes one to five off-grid sites.

[SevenCells](core/SevenCells.lean) proves that six distinct elementary
triangles on at most seven grid sites have a common vertex. All six
centres would then lie strictly inside its open unit disk. [OpenDisk](core/OpenDisk.lean)
allows at most five unit-separated points there. [SevenSites](core/SevenSites.lean)
therefore forces at least seven off-grid sites whenever there is one.

[FaceCore](core/FaceCore.lean) repeatedly removes a vacant vertex incident
to at most one selected face. Each step preserves the inequality that the
number of vacant vertices exceeds the number of faces by at most one.
[Capacity](core/Capacity.lean) bounds the number of incident occupied
faces at each vertex by five. The remaining [subfamily](core/VacantCore.lean)
uses at least eight vacancies, each incident to two through five faces.
[The resulting reduction](core/VacancyReductionFinal.lean) retains the
velocity, rank and contact constraints. Excluding this family is open.

## A finite approximation target

[UniformSeven](core/UniformSeven.lean) gives a fixed positive squared
distance and seven fixed labels separated from the entire lattice along
a sequence of critical packings approaching the limiting length.
Consequently [Approximation](core/Approximation.lean) reduces R1.H3 to
the following sufficient statement. For each fixed k and every positive
tolerance, every sufficiently late critical packing is within that
squared-distance tolerance of the lattice except for at most six labels.
The exceptions may depend on the packing. This approximation statement
remains open.

## Verified progress on the remaining case

The conjecture is still open in this development. In the original R3
numbering, [FiveCircles](core/FiveCircles.lean) proves H1 and
[OlerBridge](core/OlerBridge.lean) proves H2 by specializing the merged
LeftToSolve proof of the Folkman–Graham inequality.
[Remaining](core/Remaining.lean) gives the precise implication from R3.H3
alone to R1.H3. It still needs an exclusion of all saturated corner-occupied
packings with k ≥ 4 in the stated interval.

The additional modules address the proof by Wang, Yue and Zeng
([arXiv:2612.21789v1](https://arxiv.org/abs/2612.21789v1)).

* [CornerStrip](core/CornerStrip.lean), [Rhombus](core/Rhombus.lean),
  [PolygonOler](core/PolygonOler.lean) and [RhombusOler](core/RhombusOler.lean)
  normalize packings and derive reflected bounds.
* [DelaunayBoundary](core/DelaunayBoundary.lean) establishes forced edges
  and metric bounds for a disk with the specified incidence data.
* [TriangleWeights](core/TriangleWeights.lean) proves Lemma 3.2 in
  sine-rule coordinates and equation (3.3) from metric and incidence data.
  [WallBudget](core/WallBudget.lean) and [WallCorrection](core/WallCorrection.lean)
  extend the estimate to (3.4) under the stated wall and disk conditions.
* [DefectClassification](core/DefectClassification.lean) handles particular
  developed stars. A global classification is still required.
* [EarPair](core/EarPair.lean) reduces Lemma 9.1 to a scalar estimate.
  [CentralArea](core/CentralArea.lean) proves the scalar Lemma 9.4.
  [CentralEars](core/CentralEars.lean) uses it for Proposition 9.5 with
  exterior and surplus hypotheses.

### From a packing to a connected mesh

[RealizationReduction](core/RealizationReduction.lean) proves
`reduce_to_realizations`. The two inputs are [TriangleRealization and
ReflectedRealization](core/MeshAssembly.lean). Each now starts with a
mesh on the actual sites with a cyclic wall and tight local inequalities.
The mesh construction, boundary order and connectivity are proved here.
[MeshFlow](core/MeshFlow.lean) gives the divergence and face boundary
maps. [CycleFill](core/CycleFill.lean) through
[CycleExterior](core/CycleExterior.lean) use binary face coefficients
to control the sides of a simple cycle.

For the positive defect count, [HighBound](core/HighBound.lean) and
[FourReduction](core/FourReduction.lean) isolate short configurations.
[PairPentagons](core/PairPentagons.lean) rules out the matching case
using two rim arcs. [StripBridge](core/StripBridge.lean) proves
`Realized.three_from_layouts` under pair and triple estimates, post-flip
facts and strip layout hypotheses. [ReducedRows](core/ReducedRows.lean)
derives the middle case from the row inequalities. Its theorem
`Realized.three_from_rows` requires the two lower bounds, a strip model
and the remaining placements in the case of positive excess four.
[DoubleStrip](core/DoubleStrip.lean) proves the double position and
restricts the isolated path. Its `Realized.three_local` needs only
the corresponding local placements in addition to the two lower bounds
and strip model. The two lower bounds are now proved on both container meshes below. The strip model and local placements remain open. Even a bound of three leaves the subsequent classification and
the assembly of the area estimates to justify.

[RootWords](core/RootWords.lean) computes the displacement and signed
area of paired developed legs. [SingleRoot](core/SingleRoot.lean) proves
a version of Lemma 8.1 from these step words with closure, area two
and ordered sectors. Three consecutive unit legs would require two gaps
of at least five sectors each at a root with only nine. For a single
positive vertex with excess at most three the only surviving case has
two opposite unit legs at a degree-eight root. Construction of the
ordered development from the mesh is still required.

[MeshExact](core/MeshExact.lean) solves the face potential equation
for finite abelian groups, integers and Eisenstein coordinates on a tight
mesh with cyclic boundary. [MeshTransport](core/MeshTransport.lean),
[MeshHeading](core/MeshHeading.lean) and [CutFlow](core/CutFlow.lean)
use this to orient all triangles consistently off any connected cut
through the defects, given the wall headings.

[FlipDeficit](core/FlipDeficit.lean) counts simultaneous edge flips and
excludes zero or one residual unit by comparing cut areas modulo three.
[FlipAtlas](core/FlipAtlas.lean) gives `Realized.triangle_three` and
`Realized.rhombus_three`. They require local coordinate charts on the
exchanged faces together with the strip model and local placements.

[FlipPairing](core/FlipPairing.lean) supplies the side permutation for
the exchanged faces. [BoundaryHeading](core/BoundaryHeading.lean)
aligns the triangle and rhombus panels with their wall sectors.

For the original mesh, [CutTranslation](core/CutTranslation.lean) and
[CutAtlas](core/CutAtlas.lean) construct matching unit triangles off any
connected cut through the defects. [CutArea](core/CutArea.lean) through
[CutSpokes](core/CutSpokes.lean) derive closure and signed area, and read
leg directions from counts of sectors between exposed sides.
[PanelDevelopment](core/PanelDevelopment.lean) proves the exterior walk
identities for the two panel orders, using the site counts and Euler.

[RootClassification](core/RootClassification.lean) now gives the
single-root classification on the actual mesh, provided it has a
[Pattern](core/RootPattern.lean) of ordered spokes. This remaining
combinatorial input involves only edge incidences and sector counts.
It requires finding a cut into the paired paths with the prescribed
turns. For such a cut a root of excess three is impossible, and a root
of excess two has both degree-five terminals as neighbors.

**The unconditional range on both packing meshes is now 2 ≤ P ≤ 4.**
[MeshPath](core/MeshPath.lean) and [ChainLift](core/ChainLift.lean)
route one sixth-turn along an injective path. [BankPotential](core/BankPotential.lean)
and [BankMass](core/BankMass.lean) cancel its area contribution using
signed point masses at each vertex. [LongChart](core/LongChart.lean)
through [FlipTilt](core/FlipTilt.lean) keep the original diagonal as
the long diagonal of a rhombus. Each half has area one and the corrected
heading divergence gives exactly the new defect count.

[TiltBound](core/TiltBound.lean) proves the lower bound for any distinct
batch of critical flips, including the empty batch. This discharges both
lower bounds in `three_local` without assuming exchanged-face charts.
[DevelopedPacking](core/DevelopedPacking.lean) realizes the triangle
and reflected meshes with these bounds. [DevelopedReduction](core/DevelopedReduction.lean)
proves `reduce_to_developed` from the two remaining assembly statements.
The strip model and placements at P = 4, the lower-excess classification
and geometric assembly obligations still require proofs.

### What remains to prove

[VacancyReduction](core/VacancyReduction.lean) proves
`reduce_to_assemblies`. It takes two geometric existence statements,
`TriangleAssembly` and `ReflectedAssembly`. Both require constructing a
classified patch with compatible exterior faces, edge incidences, sectors,
weights, and area and boundary decompositions. Neither construction is
complete. [WallCounts](core/WallCounts.lean) decides which container to
use. Its site count and the Euler identity in the assembly turn the
local estimates into a contradiction in either case.

[Triangulation](core/Triangulation.lean) constructs a consistent mesh.
[DiskMetricBridge](core/DiskMetricBridge.lean) connects metric and
weighted disk data. [EarScalar](core/EarScalar.lean) supplies the remaining
scalar estimate from Lemma 9.1. [FanZigzag](core/FanZigzag.lean),
[Exterior](core/Exterior.lean) and [Vacancy](core/Vacancy.lean) combine
the local inequalities once patch and incidence data are given.

[PatchWeights](core/PatchWeights.lean) checks the lattice weights and rim
costs for the local layouts. [HighDefect](core/HighDefect.lean) rules out
several high-defect configurations subject to the incidence hypotheses
in its statements. [DiskExtraction](core/DiskExtraction.lean) and
[PatchIndex](core/PatchIndex.lean) construct a disk and edge indices
from a region and its boundary data.

### Reproduction

Use Lean 4.36.0 with Mathlib commit
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From a built Mathlib checkout,
run `lake env python3 -IBS /path/to/erdos-oler-lean4/replay.py`.
The optional `--checkout PATH` uses a local copy of open-math-agents.
The script checks three public source hashes from
[the pinned revision](https://github.com/lefttosolve2/open-math-agents/tree/62d8cbc9d65b44fb3462db99c977ea3d9ea20c8a).
It omits the upstream conjecture placeholder and the parent theorem referencing
that declaration. In the upstream Oler proof it renames deprecated conditional
lemmas and replaces one expensive congruence search with an explicit application
of congrArg. These changes leave theorem statements intact. The replay builds
in a fresh temporary directory and checks printed dependencies against the
three standard axioms.

The following original audit describes the initial release. Its PR status,
theorem counts and outstanding work are historical.

## 1. Pre-Flight Audit (`lefttosolve2/open-math-agents`, Wiki API, Failures API)

- **Wiki API** (`https://wiki.lefttosolve.com/api/problem/wp-erdos-oler-conjecture`):
  - `statements/wp-erdos-oler-conjecture.lean` — MERGED (`#3127`, 2026-11-28, CI=SUCCESS)
  - `reductions/wp-erdos-oler-conjecture.R1.lean` — MERGED (`#128368`, 2026-12-02, CI=SUCCESS)
  - `proofs/wp-erdos-oler-conjecture.R1.H1.lean` — MERGED (`#269695`, 2026-12-13, CI=SUCCESS) — **Oler's theorem** (`k ≥ 2`)
  - `proofs/wp-erdos-oler-conjecture.R1.H2.lean` — MERGED (`#179719`, 2026-12-11) — **2 circles** (`k = 2`)
  - **`wp-erdos-oler-conjecture.R1.H3`** — **OPEN, 0 proof PRs!** (ONLY remaining leaf closing the entire Erdős–Oler conjecture!)
- **Failures API** (`https://wiki.lefttosolve.com/api/failures?target=wp-erdos-oler-conjecture`): `items: []` (0 failures recorded).
- **GraphQL PR Search** (`"Oler" is:pr` — 10 total PRs):
  - `#3127` `[MERGED]` `wp-erdos-oler-conjecture`
  - `#128368` `[MERGED]` `wp-erdos-oler-conjecture.R1`
  - `#179719` `[MERGED]` `wp-erdos-oler-conjecture.R1.H2` (`#134120` CLOSED FAILURE, `#179725` CLOSED SUCCESS)
  - `#269695` `[MERGED]` `wp-erdos-oler-conjecture.R1.H1` (`#185402` OPEN no CI; `#297521` OPEN GREEN 2026-12-15 batch adds redundant `reductions/wp-erdos-oler-conjecture.R1.H1.R1.lean`)
  - **`#286895`** `[OPEN, CI=SUCCESS, 2026-12-13]` `reductions/wp-erdos-oler-conjecture.R1.H3.R1.lean` (290 lines): discretizes arbitrary real packings to an integer Eisenstein grid `ℤ × ℤ` (`snap q p = (⌊(q+2)u⌋, ⌊(q+2)v⌋)`); leaves `H1` (strict triangular grid bound) and `H2` (saturated grid bound with proper window bounds).
  - **`#289059`** `[OPEN, CI=SUCCESS, 2026-12-13]` `reductions/wp-erdos-oler-conjecture.R1.H3.R2.lean` (206 lines): proves `k = 3` (5 unit circles need side `4 + 2√3`) by 4-quarter pigeonhole and splits `H1` (`k = 4`, 9 circles) and `H2` (`k ≥ 5`).
  - **Collision check:** Our `reductions/wp-erdos-oler-conjecture.R1.H3.R3.lean` follows the **Zeng (`arXiv:2612.21789v1`) Section 2 corner-occupied continuous/Delaunay architecture**, which is completely orthogonal to `#286895` (Eisenstein grid snap) and `#289059` (`k = 3` pigeonhole split).

### Exact `def H3 : Prop :=` from `main` (`reductions/wp-erdos-oler-conjecture.R1.lean`)

```lean
/-- For `k ≥ 3`, one circle fewer than the triangular number still needs side `2 (k - 1) + 2 √3`. -/
def H3 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ a : ℝ, 0 ≤ a → Packs (k * (k + 1) / 2 - 1) a →
    2 * ((k : ℝ) - 1) + 2 * Real.sqrt 3 ≤ a
```

---

## 2. Independent Soundness Audit of `arXiv:2612.21789v1`

- **Paper:** X. Zeng, *A proof of the Erdős–Oler conjecture*, `arXiv:2612.21789v1` (Dec 2026). Note: paper explicitly states it uses no result from Tan [22] or Sahir [21].
- **Verdict: SOUND on all audited analytic, algebraic, and combinatorial components** — zero fatal gaps found.
- **Note on indexing:** Zeng uses $T_m = \binom{m+2}{2} = (m+1)(m+2)/2$ (side length $m$, $m+1$ points/side), whereas LTS uses $T_k = k(k+1)/2$ (so $m = k - 1$, inner side $\ell = a/2 - \sqrt{3} = (k-1) - \delta$). For $k = 3$ ($m = 2$, 5 circles), $\delta = 1/4$ gives $E = 5/16 > 0$, so $k = 3$ is handled separately (`H1` in `R1.H3.R3.lean`, already proved in `#289059`!), and $\delta \in (0, 1/4)$ holds cleanly for all $k \ge 4$ ($m \ge 3$).
- **Pure-stdlib Python audit** (`check_paper_inequalities.py`, exit 0):
  - **Lemma 3.2 (local angle estimate):** equality witness `(33, 33, 114)` hits margin `-3.02e-14` (exact equality as claimed); **190,895** valid triangles × 10 extreme `q`-vertices → min margin `+6.45e-04`.
  - **Lemma 9.1 (Delaunay quad estimate Eq. (9.2)):** **68,051** valid Delaunay quads → min margin `+2.05`; equilateral `(d=1, a=c=60)` hits `+5.11e-14`; corner `a = c/2` min margin `+6.95e-05`.
  - **Lemma 9.4 (central triangle Eq. (9.10)):** **150,000** central triangles → min margin `+2.10`.
  - **Section 9 / Appendix A sub-bounds:** Eq. (9.8) min margin `-1.22e-14`; Eq. (9.4) min margin `0.0`; Eq. (9.1) both bounds min margin `0.0`; `220√3 - 380 = 1.051178 > 1`; `200(√3 - 1) - 144 = 2.410162 > 0`; `min_{v∈[16,30]}(M(v) - g(v)) = 0.0`; `min S_{2.4} = -0.378458 ≥ -9/16`; `min G_1(2.4) = 0.798421 > 0.73`; `min (E.4) = 0.0`; `min F(2, u) - (45 + 45u) = 10.0`.
  - **Appendix B (5 rim weightings at scale 6):** all 4 zigzags + central triangle PASS (`F=12 ≤ 12`, `E=6 ≤ 6`, `H ∈ {10, 12} ≤ 14.4`).
  - **Appendix C (closed lattice walks):**
    - 7-step walks: `|A|=1: 6888`, `|A|=3: 2604`, `|A|=5: 504`, `|A|=7: 84` (exact match).
    - 11-step walks (Lemma 8.3): `((1,4,8), 19)`, `((2,5,9), 19)` (exact match).
    - 13-step walks (Lemma 8.3): `((4,7), 17)`, `((0,5), 15)` (exact match).
    - 15-step walks (Lemma 8.8): `njunc=0: area 25 (2), 31 (2); njunc=1: area 23 (6); njunc=3: area 19 (1)` (exact match).

### Minimal Lemma DAG Closing `R1.H3`

```
R1.H3  (k ≥ 3, Packs (T_k - 1) a → 2(k-1) + 2√3 ≤ a)
 ├── [k = 3] Base case (5 circles) — proved in #289059 (R1.H3.R2)
 └── [k ≥ 4] Assume a < 2(k-1) + 2√3, set ℓ = a/2 - √3 = (k-1) - δ
      ├── Sec 2.1 Oler convex bound (Thm 2.2) → 0 ≤ E = 2 - δ(2k+1-δ) < 2, δ ∈ (0,1/4), saturation
      ├── Sec 2.1 Davis corner occupation (Thm 2.3) → CornerOccupied  [PROVED in R1.H3.R3.lean]
      ├── Sec 2.1–2.2 Boundary chains & reflection (Lem 2.4, 2.6, Prop 2.8)
      │     → triangulated Delaunay disk T (R < 1) + exterior T̂ (E₀ < 2, W + E_b = E₀)
      │       [link bounds, rhombus surplus, empty lower disk PROVED in R1.H3.R3.lean]
      ├── Sec 3 Weighted angle inequality (Lem 3.1 ← Lem 3.2 / App E) → (4.1): σ(a) < 10/3
      │     [p_pair_nonneg, extreme_weight_reduction, eq (9.1), wall bound PROVED in ErdosOlerCore.lean]
      ├── Sec 4 Degree bounds (Lem 4.1, Cor 4.2, Lem 4.3, Lem 4.4) → 2 ≤ P ≤ 6, d_v ≤ 3, no Δ if P ≥ 4
      │     [ALL proved from (4.1) / planar bound in ErdosOlerCore.lean]
      ├── Sec 5 Equilateral surface, flips & signed area (Lem 5.1, Thm 5.2, Lem 5.3, Lem 5.7)
      │     [Lem 5.1 σ-diff, Eis rot60/norm/cross, walk parity PROVED in ErdosOlerCore.lean]
      ├── Sec 6–8 Classification (Prop 6.6, Lem 7.3–7.4, Prop 8.9 → Thm 8.10)
      │     → only 3 hexagonal vacancies: Fan (P=2), Zigzag (P=2), Central triangle (P=3)
      └── Sec 9 Vacancy area contradiction (Lem 9.1, Prop 9.2, Prop 9.3, Lem 9.4, Prop 9.5)
            → E₀ ≥ 2, contradicting E₀ < 2!
            [App B face/edge/wall kernel checks + Prop 9.2/9.3/9.5 cancellations PROVED in ErdosOlerCore.lean]
```

---

## 3. Lean 4 `v4.36.0` Deliverables & Verification Status

Pinned environment: `leanprover/lean4:v4.36.0` + `mathlib4@fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (built in `build/proj/` against upstream `OMAStatements.S_wp_erdos_oler_conjecture` and `OMAReductions.R_wp_erdos_oler_conjecture_R1`).

| File | Lines | SHA-256 | Compile | Forbidden Tokens | Axioms |
|---|---:|---|---|---|---|
| `reductions/wp-erdos-oler-conjecture.R1.H3.R3.lean` | 754 | `34fb9aacd0908d1b98612f56130be1cfca018596c662c6a80155b23a7f9b22e0` | **EXIT 0 (0 errors, 0 warnings)** | **0** | **`⊆ {propext, Classical.choice, Quot.sound}`** (9/9 audited) |
| `core/ErdosOlerCore.lean` | 974 | `fcf32fd48ba40f26d44af6b19805f7fb5e92d0d08432c00689ff9e0b850c44a9` | **EXIT 0 (0 errors, 4 deprecation hints)** | **0** | **`⊆ {propext, Classical.choice, Quot.sound}`** (36/36 audited) |
| `check_paper_inequalities.py` | 426 | `d129824f68c20acaa973696f1a93f28a38b98512ac10d2769e5977109a757765` | **EXIT 0 (pure stdlib)** | N/A | N/A |

### What Is Kernel-Proved (Zero `sorry`)

1. **`reductions/wp-erdos-oler-conjecture.R1.H3.R3.lean`** (LTS-format PR-ready reduction):
   - `closedBall_subset_eqTriangle_iff` — exact inset triangle characterization
   - `inset_corners_subset` & `inset_corner_dists` — inset corners and pairwise distance `a - 2√3`
   - `two_circles_side` — `Packs 2 a → 2 + 2√3 ≤ a` (giving `ℓ ≥ 1`)
   - `saturated_of_not_packs_succ` — saturation from `¬ Packs (m + 1) a`
   - `corner_sector_move_dist`, `inset_triangle_in_sector`, `occupy_one_corner`, **`corner_occupation`** (full proof of Davis 1995 / Zeng Theorem 2.3!)
   - `surplus_delta_bound_of_nonneg` — exact `E = 2 - δ(2k + 1 - δ) < 2` and `0 < δ < 1/4` for `k ≥ 4`
   - `link_projection_and_excess` — Lemma 2.4 Eq. (2.2) and `F_i ≥ (√3 - 1)(u + v)/2`
   - `rhombus_surplus_lt_two` — `2(E - 1 + δ) < 2`
   - `empty_lower_unit_disk_right` — Lemma 2.6 lower-circle empty-disk criterion
   - `heron_area_sq`, `boundary_loss_bound`, `wall_drop_bound`, `fan_coeff_gt_one`
   - `theorem main : H1 → H2 → H3 → OMA.R_wp_erdos_oler_conjecture_R1.H3`
     - `H1`: `k = 3` (5 circles)
     - `H2`: Oler's convex triangle bound (`2m ≤ ℓ² + 3ℓ + 2` for `Packs m a`)
     - `H3`: `¬ CornerOccupied (k*(k+1)/2 - 1) a` for `k ≥ 4`, `δ ∈ (0, 1/4)`

2. **`core/ErdosOlerCore.lean`** (36 audited theorems):
   - Section 3: `p_pair_nonneg`, `extreme_weight_reduction` (Eq. E.1), `p_abs_le_62`, `boundary_loss_bound`, `inclination_correction_bound`
   - Section 4: `lemma_4_1`, `corollary_4_2_P_le_6`, `corollary_4_2_deg_le_3`, `corollary_4_2_pair_le_3`, `corollary_4_2_double_unique`, `corollary_4_2_triangle_le_3`, `corollary_4_2_triangle_free`, `lemma_4_3`, `lemma_4_4_arithmetic`
   - Section 5: `lemma_5_1_sigma_diff`, Eisenstein `rot60` / `hexNorm` / `eisCross` lemmas, `closed_walk_area_parity` (`A ≡ L mod 2`)
   - Appendix B (pure kernel `rfl`, zero `native_decide`): all 15 face/edge/wall checkers for all 4 zigzags (`z1..z4`) and central triangle (`c`) — `F ≤ 12`, `E ≤ 6`, `H ≤ 14` (`5H = 70 ≤ 72`)
   - Section 9 / Appendix A: `prop_9_2_zigzag_contradiction`, `prop_9_3_fan_contradiction`, `prop_9_5_central_contradiction`, `fan_leftover_coeff`, `appendix_a_eq_9_7_bounds`

---

## 4. PR Recommendation

- **Ready for coordinator review (do NOT open PR automatically per directive):**
  - `reductions/wp-erdos-oler-conjecture.R1.H3.R3.lean` is a **drop-in, warning-free, axiom-clean LTS reduction** that does not collide with `#286895` (`R1.H3.R1`) or `#289059` (`R1.H3.R2`).
  - Note: per the standing directive ("don't make PRs yet unless closing the problem"), hold PR submission until either (a) we decide to open the reduction PR to establish the clean Zeng/Davis `R1.H3.R3` frontier (recommended if we want to close `wp-erdos-oler-conjecture` leaf-by-leaf, since `R1.H1` and `R1.H2` are already merged), or (b) we formalize the remaining analytic/topological bridge (Oler's polygonal bound Thm 2.1/2.2, Delaunay Thm 2.5, Lemma 3.2 full proof, Sections 6–8, and Lemmas 9.1/9.4) to close `H3` outright.
  - Fastest incremental follow-up: split `R1.H3.R3.H2` (Oler's convex bound) and `R1.H3.R3.H1` (`k = 3`, already proved in `#289059`) out cleanly, and promote `ErdosOlerCore.lean` theorems into leaf proofs as the Zeng DAG reductions land.

## Disk edge accounting for equation (3.3)

[DiskEdges.lean](core/DiskEdges.lean) proves the passage from (3.5) to
(3.3) in Wang, Yue and Zeng, arXiv:2612.21789v1. The chord bounds for
sine and cosine give the obtuse boundary estimate. Each interior pair
has nonnegative combined charge. An explicit bijection from face sides
to paired and boundary edges prevents omissions or double counting.

The theorem `ErdosOlerCore.lemma_3_1_eq_3_3` assumes the local inequality
(3.5), the incidence bijection and the stated metric and weight conditions.
Constructing those data for a packing and proving (3.4) remain open here.

From the repository root with a Lean 4.36.0 Mathlib environment on
LEAN_PATH, run the following commands.

```sh
cd core
lean -o ErdosOlerCore.olean ErdosOlerCore.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean DiskEdges.lean
```

The second command invoking Lean prints the dependencies of all five
new theorems. Each uses only propext, Classical.choice and Quot.sound.
