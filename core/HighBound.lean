import FiveWitness
import RimFive
import FiveAssembly

namespace ErdosOlerCore.HighDefect
open Delaunay
noncomputable section

variable {V T I W : Type*} [Fintype V] [DecidableEq V]
  {M : Mesh V T I W} [Fintype T] [Fintype I] [Fintype W]
  {L : Walls M}

theorem five_excluded (H : L.Tight) (centers : QuadCenters L) (bound : FiveRimBound M)
    (lower : DoubleLower L) : posExcess L.defect ≠ 5 := by
  intro hp
  have sq := centers.positive H (by omega)
  cases five_labeled H hp sq with
  | path p labels adj =>
    exact path_excluded H hp lower (separated_rule H centers) (isolated_rule H centers) labels adj
  | cycle p labels adj =>
    rcases pentagon_shape H bound p labels adj with ⟨_,hn,had⟩|⟨_,_,ha,hb,hi,hab,pa,pb⟩
    · exact wheel_excluded H hp labels adj hn had
    · exact pentagon_excluded H hp labels ha hb hi hab pa pb
  | square p labels rim leaf =>
    exact square_excluded H hp lower sq (isolated_rule H centers) labels rim leaf
  | double p labels rim => exact double_excluded H hp lower labels rim

#print axioms five_excluded

/-- Lemma 7.3, with the two local rim bounds of Lemma 4.4 and
the two post-flip lower bounds of Lemma 5.3 as inputs. -/
theorem high_bound (H : L.Tight) (centers : QuadCenters L) (bound : FiveRimBound M)
    (pair : DoubleLower L) (triple : TripleLower L) : posExcess L.defect ≤ 4 := by
  by_contra! h
  have := five_excluded H centers bound pair
  have := six_excluded H (centers.positive H (by omega)) triple
  have := L.positive_mass H
  omega

#print axioms high_bound

end
end ErdosOlerCore.HighDefect
