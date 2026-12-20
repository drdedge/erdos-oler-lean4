import PositiveGraph

/-! Finite certificates for Lemma 7.1 of Wang, Yue and Zeng.
Read the edge indicators in lexicographic order, most significant bit
first. For instance 5 on three vertices is 101, the path 01, 12.
The first subscript records the number of vertices and the second the
presence of a double defect at zero. Each certificate introduces a bit
only after checking constraints supported on earlier bits. This avoids
checking all completions of an impossible prefix. The rank tests are
necessary comparisons against transpositions. PositiveShape handles
the residual isomorphisms. Each check theorem instantiates the finite
certificate from the disk inequalities. -/

namespace ErdosOlerCore.Delaunay.Walls
noncomputable section
variable {V T I W : Type*} {M : Mesh V T I W} {L : Walls M}
variable [Fintype V] [Fintype T] [Fintype I] [Fintype W] [DecidableEq V]
variable (H : L.Tight)

-- 3 1 3 [5, 6]
def edges3 : List (Fin 3 × Fin 3) := [(0,1),(0,2),(1,2)]
def masks31 : List ℕ := [5,6]
set_option synthInstance.maxSize 10000 in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
theorem cert31 :
    ∀ e01 : Bool,
    ∀ e02 : Bool,
    rank [e02,e01] ≤ rank [e01,e02] →
    ∀ e12 : Bool,
    (e01 && e12 && e02) = false →
    16 ≤ 12 + density [[false,e01,e02],[e01,false,e12],[e02,e12,false]] →
    rank [e01,e02,e12] ∈ masks31 := by
  decide +kernel

#print axioms cert31

set_option maxHeartbeats 800000 in
include H in
theorem check31 {g : Fin 3 → V} (h : Best L true g edges3) (hp : 4 ≤ posExcess L.defect) :
    rank (word M g edges3) ∈ masks31 :=
  cert31
    (adjBit M g 0 1)
    (adjBit M g 0 2)
    (h.swap 1 2 (by decide) 2)
    (adjBit M g 1 2)
    (h.1.triple H hp 0 1 2)
    (h.1.density_bound H [0,1,2] (by decide))

#print axioms check31

-- 4 0 9 [33, 48, 50, 51, 56]
def edges4 : List (Fin 4 × Fin 4) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def masks40 : List ℕ := [33,48,50,51,56]
set_option synthInstance.maxSize 10000 in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
theorem cert40 :
    ∀ e01 : Bool,
    ∀ e02 : Bool,
    rank [e02,e01] ≤ rank [e01,e02] →
    ∀ e03 : Bool,
    rank [e03,e02,e01] ≤ rank [e01,e02,e03] →
    rank [e01,e03,e02] ≤ rank [e01,e02,e03] →
    ∀ e12 : Bool,
    (e01 && e12 && e02) = false →
    ∀ e13 : Bool,
    rank [e01,e12,e13,e02,e03] ≤ rank [e01,e02,e03,e12,e13] →
    rank [e01,e03,e02,e13,e12] ≤ rank [e01,e02,e03,e12,e13] →
    ∀ e23 : Bool,
    rank [e12,e02,e23,e01,e13,e03] ≤ rank [e01,e02,e03,e12,e13,e23] →
    rank [e02,e01,e03,e12,e23,e13] ≤ rank [e01,e02,e03,e12,e13,e23] →
    16 ≤ 12 + density [[false,e01,e02,e03],[e01,false,e12,e13],[e02,e12,false,e23],[e03,e13,e23,false]] →
    rank [e01,e02,e03,e12,e13,e23] ∈ masks40 := by
  decide +kernel

#print axioms cert40

set_option maxHeartbeats 800000 in
include H in
theorem check40 {g : Fin 4 → V} (h : Best L false g edges4) (hp : 4 ≤ posExcess L.defect) :
    rank (word M g edges4) ∈ masks40 :=
  cert40
    (adjBit M g 0 1)
    (adjBit M g 0 2)
    (h.swap 1 2 (by decide) 2)
    (adjBit M g 0 3)
    (h.swap 1 3 (by decide) 3)
    (h.swap 2 3 (by decide) 3)
    (adjBit M g 1 2)
    (h.1.triple H hp 0 1 2)
    (adjBit M g 1 3)
    (h.swap 0 1 (by decide) 5)
    (h.swap 2 3 (by decide) 5)
    (adjBit M g 2 3)
    (h.swap 0 2 (by decide) 6)
    (h.swap 1 2 (by decide) 6)
    (h.1.density_bound H [0,1,2,3] (by decide))

#print axioms check40

-- 4 1 11 [51]
def masks41 : List ℕ := [51]
set_option synthInstance.maxSize 10000 in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
theorem cert41 :
    ∀ e01 : Bool,
    ∀ e02 : Bool,
    rank [e02,e01] ≤ rank [e01,e02] →
    ∀ e03 : Bool,
    rank [e03,e02,e01] ≤ rank [e01,e02,e03] →
    rank [e01,e03,e02] ≤ rank [e01,e02,e03] →
    ∀ e12 : Bool,
    (e01 && e12 && e02) = false →
    16 ≤ 12 + density [[false,e01,e02],[e01,false,e12],[e02,e12,false]] →
    ∀ e13 : Bool,
    rank [e01,e03,e02,e13,e12] ≤ rank [e01,e02,e03,e12,e13] →
    16 ≤ 12 + density [[false,e01,e03],[e01,false,e13],[e03,e13,false]] →
    ∀ e23 : Bool,
    rank [e02,e01,e03,e12,e23,e13] ≤ rank [e01,e02,e03,e12,e13,e23] →
    (e12 && e23 && e13) = false →
    16 ≤ 12 + density [[false,e02,e03],[e02,false,e23],[e03,e23,false]] →
    20 ≤ 12 + density [[false,e01,e02,e03],[e01,false,e12,e13],[e02,e12,false,e23],[e03,e13,e23,false]] →
    rank [e01,e02,e03,e12,e13,e23] ∈ masks41 := by
  decide +kernel

#print axioms cert41

set_option maxHeartbeats 800000 in
include H in
theorem check41 {g : Fin 4 → V} (h : Best L true g edges4) (hp : 4 ≤ posExcess L.defect) :
    rank (word M g edges4) ∈ masks41 :=
  cert41
    (adjBit M g 0 1)
    (adjBit M g 0 2)
    (h.swap 1 2 (by decide) 2)
    (adjBit M g 0 3)
    (h.swap 1 3 (by decide) 3)
    (h.swap 2 3 (by decide) 3)
    (adjBit M g 1 2)
    (h.1.triple H hp 0 1 2)
    (h.1.density_bound H [0,1,2] (by decide))
    (adjBit M g 1 3)
    (h.swap 2 3 (by decide) 5)
    (h.1.density_bound H [0,1,3] (by decide))
    (adjBit M g 2 3)
    (h.swap 1 2 (by decide) 6)
    (h.1.triple H hp 1 2 3)
    (h.1.density_bound H [0,2,3] (by decide))
    (h.1.density_bound H [0,1,2,3] (by decide))

#print axioms check41

-- 5 0 26 [785, 786, 787, 788, 796, 906]
def edges5 : List (Fin 5 × Fin 5) := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
def masks50 : List ℕ := [785,786,787,788,796,906]
set_option synthInstance.maxSize 10000 in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
theorem cert50 :
    ∀ e01 : Bool,
    ∀ e02 : Bool,
    rank [e02,e01] ≤ rank [e01,e02] →
    ∀ e03 : Bool,
    rank [e03,e02,e01] ≤ rank [e01,e02,e03] →
    rank [e01,e03,e02] ≤ rank [e01,e02,e03] →
    ∀ e04 : Bool,
    rank [e04,e02,e03,e01] ≤ rank [e01,e02,e03,e04] →
    rank [e01,e04,e03,e02] ≤ rank [e01,e02,e03,e04] →
    rank [e01,e02,e04,e03] ≤ rank [e01,e02,e03,e04] →
    ∀ e12 : Bool,
    (e01 && e12 && e02) = false →
    ∀ e13 : Bool,
    rank [e01,e03,e02,e04,e13,e12] ≤ rank [e01,e02,e03,e04,e12,e13] →
    ∀ e14 : Bool,
    rank [e01,e12,e13,e14,e02,e03,e04] ≤ rank [e01,e02,e03,e04,e12,e13,e14] →
    rank [e01,e04,e03,e02,e14,e13,e12] ≤ rank [e01,e02,e03,e04,e12,e13,e14] →
    rank [e01,e02,e04,e03,e12,e14,e13] ≤ rank [e01,e02,e03,e04,e12,e13,e14] →
    ∀ e23 : Bool,
    (e02 && e23 && e03) = false →
    16 ≤ 12 + density [[false,e01,e02,e03],[e01,false,e12,e13],[e02,e12,false,e23],[e03,e13,e23,false]] →
    ∀ e24 : Bool,
    rank [e02,e01,e03,e04,e12,e23,e24,e13,e14] ≤ rank [e01,e02,e03,e04,e12,e13,e14,e23,e24] →
    rank [e01,e02,e04,e03,e12,e14,e13,e24,e23] ≤ rank [e01,e02,e03,e04,e12,e13,e14,e23,e24] →
    16 ≤ 12 + density [[false,e01,e02,e04],[e01,false,e12,e14],[e02,e12,false,e24],[e04,e14,e24,false]] →
    (e01 && e13 && e14 && e02 && e23 && e24) = false →
    ∀ e34 : Bool,
    rank [e13,e23,e03,e34,e12,e01,e14,e02,e24,e04] ≤ rank [e01,e02,e03,e04,e12,e13,e14,e23,e24,e34] →
    rank [e03,e02,e01,e04,e23,e13,e34,e12,e24,e14] ≤ rank [e01,e02,e03,e04,e12,e13,e14,e23,e24,e34] →
    rank [e01,e03,e02,e04,e13,e12,e14,e23,e34,e24] ≤ rank [e01,e02,e03,e04,e12,e13,e14,e23,e24,e34] →
    (e13 && e34 && e14) = false →
    (e23 && e34 && e24) = false →
    16 ≤ 12 + density [[false,e01,e03,e04],[e01,false,e13,e14],[e03,e13,false,e34],[e04,e14,e34,false]] →
    16 ≤ 12 + density [[false,e02,e03,e04],[e02,false,e23,e24],[e03,e23,false,e34],[e04,e24,e34,false]] →
    16 ≤ 12 + density [[false,e12,e13,e14],[e12,false,e23,e24],[e13,e23,false,e34],[e14,e24,e34,false]] →
    (e01 && e02 && e03 && e14 && e24 && e34) = false →
    rank [e01,e02,e03,e04,e12,e13,e14,e23,e24,e34] ∈ masks50 := by
  decide +kernel

#print axioms cert50

set_option maxHeartbeats 800000 in
include H in
theorem check50 {g : Fin 5 → V} (h : Best L false g edges5) (hp : 4 ≤ posExcess L.defect) (hb : NoBiclique L) :
    rank (word M g edges5) ∈ masks50 :=
  cert50
    (adjBit M g 0 1)
    (adjBit M g 0 2)
    (h.swap 1 2 (by decide) 2)
    (adjBit M g 0 3)
    (h.swap 1 3 (by decide) 3)
    (h.swap 2 3 (by decide) 3)
    (adjBit M g 0 4)
    (h.swap 1 4 (by decide) 4)
    (h.swap 2 4 (by decide) 4)
    (h.swap 3 4 (by decide) 4)
    (adjBit M g 1 2)
    (h.1.triple H hp 0 1 2)
    (adjBit M g 1 3)
    (h.swap 2 3 (by decide) 6)
    (adjBit M g 1 4)
    (h.swap 0 1 (by decide) 7)
    (h.swap 2 4 (by decide) 7)
    (h.swap 3 4 (by decide) 7)
    (adjBit M g 2 3)
    (h.1.triple H hp 0 2 3)
    (h.1.density_bound H [0,1,2,3] (by decide))
    (adjBit M g 2 4)
    (h.swap 1 2 (by decide) 9)
    (h.swap 3 4 (by decide) 9)
    (h.1.density_bound H [0,1,2,4] (by decide))
    (h.1.biclique hb 1 2 0 3 4 (by decide))
    (adjBit M g 3 4)
    (h.swap 0 3 (by decide) 10)
    (h.swap 1 3 (by decide) 10)
    (h.swap 2 3 (by decide) 10)
    (h.1.triple H hp 1 3 4)
    (h.1.triple H hp 2 3 4)
    (h.1.density_bound H [0,1,3,4] (by decide))
    (h.1.density_bound H [0,2,3,4] (by decide))
    (h.1.density_bound H [1,2,3,4] (by decide))
    (h.1.biclique hb 0 4 1 2 3 (by decide))

#print axioms check50

-- 5 1 18 []
def masks51 : List ℕ := []
set_option synthInstance.maxSize 10000 in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
theorem cert51 :
    ∀ e01 : Bool,
    ∀ e02 : Bool,
    rank [e02,e01] ≤ rank [e01,e02] →
    ∀ e03 : Bool,
    rank [e03,e02,e01] ≤ rank [e01,e02,e03] →
    rank [e01,e03,e02] ≤ rank [e01,e02,e03] →
    ∀ e04 : Bool,
    rank [e04,e02,e03,e01] ≤ rank [e01,e02,e03,e04] →
    rank [e01,e04,e03,e02] ≤ rank [e01,e02,e03,e04] →
    rank [e01,e02,e04,e03] ≤ rank [e01,e02,e03,e04] →
    ∀ e12 : Bool,
    (e01 && e12 && e02) = false →
    16 ≤ 12 + density [[false,e01,e02],[e01,false,e12],[e02,e12,false]] →
    ∀ e13 : Bool,
    rank [e01,e03,e02,e04,e13,e12] ≤ rank [e01,e02,e03,e04,e12,e13] →
    16 ≤ 12 + density [[false,e01,e03],[e01,false,e13],[e03,e13,false]] →
    ∀ e14 : Bool,
    rank [e01,e04,e03,e02,e14,e13,e12] ≤ rank [e01,e02,e03,e04,e12,e13,e14] →
    16 ≤ 12 + density [[false,e01,e04],[e01,false,e14],[e04,e14,false]] →
    ∀ e23 : Bool,
    (e02 && e23 && e03) = false →
    (e12 && e23 && e13) = false →
    16 ≤ 12 + density [[false,e02,e03],[e02,false,e23],[e03,e23,false]] →
    20 ≤ 12 + density [[false,e01,e02,e03],[e01,false,e12,e13],[e02,e12,false,e23],[e03,e13,e23,false]] →
    ∀ e24 : Bool,
    16 ≤ 12 + density [[false,e02,e04],[e02,false,e24],[e04,e24,false]] →
    (e01 && e13 && e14 && e02 && e23 && e24) = false →
    ∀ e34 : Bool,
    rank [e01,e02,e03,e04,e12,e13,e14,e23,e24,e34] ∈ masks51 := by
  decide +kernel

#print axioms cert51

set_option maxHeartbeats 800000 in
include H in
theorem check51 {g : Fin 5 → V} (h : Best L true g edges5) (hp : 4 ≤ posExcess L.defect) (hb : NoBiclique L) :
    rank (word M g edges5) ∈ masks51 :=
  cert51
    (adjBit M g 0 1)
    (adjBit M g 0 2)
    (h.swap 1 2 (by decide) 2)
    (adjBit M g 0 3)
    (h.swap 1 3 (by decide) 3)
    (h.swap 2 3 (by decide) 3)
    (adjBit M g 0 4)
    (h.swap 1 4 (by decide) 4)
    (h.swap 2 4 (by decide) 4)
    (h.swap 3 4 (by decide) 4)
    (adjBit M g 1 2)
    (h.1.triple H hp 0 1 2)
    (h.1.density_bound H [0,1,2] (by decide))
    (adjBit M g 1 3)
    (h.swap 2 3 (by decide) 6)
    (h.1.density_bound H [0,1,3] (by decide))
    (adjBit M g 1 4)
    (h.swap 2 4 (by decide) 7)
    (h.1.density_bound H [0,1,4] (by decide))
    (adjBit M g 2 3)
    (h.1.triple H hp 0 2 3)
    (h.1.triple H hp 1 2 3)
    (h.1.density_bound H [0,2,3] (by decide))
    (h.1.density_bound H [0,1,2,3] (by decide))
    (adjBit M g 2 4)
    (h.1.density_bound H [0,2,4] (by decide))
    (h.1.biclique hb 1 2 0 3 4 (by decide))
    (adjBit M g 3 4)

#print axioms check51

-- 6 0 47 [24851, 28882]
def edges6 : List (Fin 6 × Fin 6) := [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]
def masks60 : List ℕ := [24851,28882]
set_option synthInstance.maxSize 10000 in
set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
theorem cert60 :
    ∀ e01 : Bool,
    ∀ e02 : Bool,
    rank [e02,e01] ≤ rank [e01,e02] →
    ∀ e03 : Bool,
    rank [e03,e02,e01] ≤ rank [e01,e02,e03] →
    rank [e01,e03,e02] ≤ rank [e01,e02,e03] →
    ∀ e04 : Bool,
    rank [e04,e02,e03,e01] ≤ rank [e01,e02,e03,e04] →
    rank [e01,e04,e03,e02] ≤ rank [e01,e02,e03,e04] →
    rank [e01,e02,e04,e03] ≤ rank [e01,e02,e03,e04] →
    ∀ e05 : Bool,
    rank [e05,e02,e03,e04,e01] ≤ rank [e01,e02,e03,e04,e05] →
    rank [e01,e05,e03,e04,e02] ≤ rank [e01,e02,e03,e04,e05] →
    rank [e01,e02,e05,e04,e03] ≤ rank [e01,e02,e03,e04,e05] →
    rank [e01,e02,e03,e05,e04] ≤ rank [e01,e02,e03,e04,e05] →
    ∀ e12 : Bool,
    (e01 && e12 && e02) = false →
    ∀ e13 : Bool,
    rank [e01,e03,e02,e04,e05,e13,e12] ≤ rank [e01,e02,e03,e04,e05,e12,e13] →
    ∀ e14 : Bool,
    rank [e01,e04,e03,e02,e05,e14,e13,e12] ≤ rank [e01,e02,e03,e04,e05,e12,e13,e14] →
    rank [e01,e02,e04,e03,e05,e12,e14,e13] ≤ rank [e01,e02,e03,e04,e05,e12,e13,e14] →
    ∀ e15 : Bool,
    rank [e01,e12,e13,e14,e15,e02,e03,e04,e05] ≤ rank [e01,e02,e03,e04,e05,e12,e13,e14,e15] →
    rank [e01,e05,e03,e04,e02,e15,e13,e14,e12] ≤ rank [e01,e02,e03,e04,e05,e12,e13,e14,e15] →
    rank [e01,e02,e05,e04,e03,e12,e15,e14,e13] ≤ rank [e01,e02,e03,e04,e05,e12,e13,e14,e15] →
    rank [e01,e02,e03,e05,e04,e12,e13,e15,e14] ≤ rank [e01,e02,e03,e04,e05,e12,e13,e14,e15] →
    ∀ e23 : Bool,
    (e02 && e23 && e03) = false →
    16 ≤ 12 + density [[false,e01,e02,e03],[e01,false,e12,e13],[e02,e12,false,e23],[e03,e13,e23,false]] →
    ∀ e24 : Bool,
    rank [e01,e02,e04,e03,e05,e12,e14,e13,e15,e24,e23] ≤ rank [e01,e02,e03,e04,e05,e12,e13,e14,e15,e23,e24] →
    16 ≤ 12 + density [[false,e01,e02,e04],[e01,false,e12,e14],[e02,e12,false,e24],[e04,e14,e24,false]] →
    (e01 && e13 && e14 && e02 && e23 && e24) = false →
    ∀ e25 : Bool,
    rank [e02,e01,e03,e04,e05,e12,e23,e24,e25,e13,e14,e15] ≤ rank [e01,e02,e03,e04,e05,e12,e13,e14,e15,e23,e24,e25] →
    rank [e01,e02,e05,e04,e03,e12,e15,e14,e13,e25,e24,e23] ≤ rank [e01,e02,e03,e04,e05,e12,e13,e14,e15,e23,e24,e25] →
    rank [e01,e02,e03,e05,e04,e12,e13,e15,e14,e23,e25,e24] ≤ rank [e01,e02,e03,e04,e05,e12,e13,e14,e15,e23,e24,e25] →
    16 ≤ 12 + density [[false,e01,e02,e05],[e01,false,e12,e15],[e02,e12,false,e25],[e05,e15,e25,false]] →
    (e01 && e14 && e15 && e02 && e24 && e25) = false →
    ∀ e34 : Bool,
    (e03 && e34 && e04) = false →
    (e13 && e34 && e14) = false →
    (e23 && e34 && e24) = false →
    16 ≤ 12 + density [[false,e01,e03,e04],[e01,false,e13,e14],[e03,e13,false,e34],[e04,e14,e34,false]] →
    16 ≤ 12 + density [[false,e02,e03,e04],[e02,false,e23,e24],[e03,e23,false,e34],[e04,e24,e34,false]] →
    16 ≤ 12 + density [[false,e12,e13,e14],[e12,false,e23,e24],[e13,e23,false,e34],[e14,e24,e34,false]] →
    (e01 && e02 && e03 && e14 && e24 && e34) = false →
    ∀ e35 : Bool,
    rank [e13,e23,e03,e34,e35,e12,e01,e14,e15,e02,e24,e25,e04,e05] ≤ rank [e01,e02,e03,e04,e05,e12,e13,e14,e15,e23,e24,e25,e34,e35] →
    rank [e03,e02,e01,e04,e05,e23,e13,e34,e35,e12,e24,e25,e14,e15] ≤ rank [e01,e02,e03,e04,e05,e12,e13,e14,e15,e23,e24,e25,e34,e35] →
    rank [e01,e03,e02,e04,e05,e13,e12,e14,e15,e23,e34,e35,e24,e25] ≤ rank [e01,e02,e03,e04,e05,e12,e13,e14,e15,e23,e24,e25,e34,e35] →
    rank [e01,e02,e03,e05,e04,e12,e13,e15,e14,e23,e25,e24,e35,e34] ≤ rank [e01,e02,e03,e04,e05,e12,e13,e14,e15,e23,e24,e25,e34,e35] →
    16 ≤ 12 + density [[false,e02,e03,e05],[e02,false,e23,e25],[e03,e23,false,e35],[e05,e25,e35,false]] →
    16 ≤ 12 + density [[false,e12,e13,e15],[e12,false,e23,e25],[e13,e23,false,e35],[e15,e25,e35,false]] →
    ∀ e45 : Bool,
    (e14 && e45 && e15) = false →
    (e24 && e45 && e25) = false →
    (e34 && e45 && e35) = false →
    16 ≤ 12 + density [[false,e01,e04,e05],[e01,false,e14,e15],[e04,e14,false,e45],[e05,e15,e45,false]] →
    16 ≤ 12 + density [[false,e02,e04,e05],[e02,false,e24,e25],[e04,e24,false,e45],[e05,e25,e45,false]] →
    16 ≤ 12 + density [[false,e03,e04,e05],[e03,false,e34,e35],[e04,e34,false,e45],[e05,e35,e45,false]] →
    rank [e01,e02,e03,e04,e05,e12,e13,e14,e15,e23,e24,e25,e34,e35,e45] ∈ masks60 := by
  decide +kernel

#print axioms cert60

set_option maxHeartbeats 800000 in
include H in
theorem check60 {g : Fin 6 → V} (h : Best L false g edges6) (hp : 4 ≤ posExcess L.defect) (hb : NoBiclique L) :
    rank (word M g edges6) ∈ masks60 :=
  cert60
    (adjBit M g 0 1)
    (adjBit M g 0 2)
    (h.swap 1 2 (by decide) 2)
    (adjBit M g 0 3)
    (h.swap 1 3 (by decide) 3)
    (h.swap 2 3 (by decide) 3)
    (adjBit M g 0 4)
    (h.swap 1 4 (by decide) 4)
    (h.swap 2 4 (by decide) 4)
    (h.swap 3 4 (by decide) 4)
    (adjBit M g 0 5)
    (h.swap 1 5 (by decide) 5)
    (h.swap 2 5 (by decide) 5)
    (h.swap 3 5 (by decide) 5)
    (h.swap 4 5 (by decide) 5)
    (adjBit M g 1 2)
    (h.1.triple H hp 0 1 2)
    (adjBit M g 1 3)
    (h.swap 2 3 (by decide) 7)
    (adjBit M g 1 4)
    (h.swap 2 4 (by decide) 8)
    (h.swap 3 4 (by decide) 8)
    (adjBit M g 1 5)
    (h.swap 0 1 (by decide) 9)
    (h.swap 2 5 (by decide) 9)
    (h.swap 3 5 (by decide) 9)
    (h.swap 4 5 (by decide) 9)
    (adjBit M g 2 3)
    (h.1.triple H hp 0 2 3)
    (h.1.density_bound H [0,1,2,3] (by decide))
    (adjBit M g 2 4)
    (h.swap 3 4 (by decide) 11)
    (h.1.density_bound H [0,1,2,4] (by decide))
    (h.1.biclique hb 1 2 0 3 4 (by decide))
    (adjBit M g 2 5)
    (h.swap 1 2 (by decide) 12)
    (h.swap 3 5 (by decide) 12)
    (h.swap 4 5 (by decide) 12)
    (h.1.density_bound H [0,1,2,5] (by decide))
    (h.1.biclique hb 1 2 0 4 5 (by decide))
    (adjBit M g 3 4)
    (h.1.triple H hp 0 3 4)
    (h.1.triple H hp 1 3 4)
    (h.1.triple H hp 2 3 4)
    (h.1.density_bound H [0,1,3,4] (by decide))
    (h.1.density_bound H [0,2,3,4] (by decide))
    (h.1.density_bound H [1,2,3,4] (by decide))
    (h.1.biclique hb 0 4 1 2 3 (by decide))
    (adjBit M g 3 5)
    (h.swap 0 3 (by decide) 14)
    (h.swap 1 3 (by decide) 14)
    (h.swap 2 3 (by decide) 14)
    (h.swap 4 5 (by decide) 14)
    (h.1.density_bound H [0,2,3,5] (by decide))
    (h.1.density_bound H [1,2,3,5] (by decide))
    (adjBit M g 4 5)
    (h.1.triple H hp 1 4 5)
    (h.1.triple H hp 2 4 5)
    (h.1.triple H hp 3 4 5)
    (h.1.density_bound H [0,1,4,5] (by decide))
    (h.1.density_bound H [0,2,4,5] (by decide))
    (h.1.density_bound H [0,3,4,5] (by decide))

#print axioms check60

end
end ErdosOlerCore.Delaunay.Walls
