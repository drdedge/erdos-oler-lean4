import MeshAssembly
import MeshConnected

namespace OMA.R_wp_erdos_oler_conjecture_R1_H3_R3

/-- Only geometric realization of the two assemblies remains in this route.
The hypotheses quantify over actual tight meshes obtained from the packing. -/
theorem reduce_to_realizations
    (tr : TriangleRealization) (rh : ReflectedRealization) :
    OMA.R_wp_erdos_oler_conjecture_R1.H3 :=
  reduce_to_assemblies (triangle_assembly tr) (reflected_assembly rh)

#print axioms reduce_to_realizations
end OMA.R_wp_erdos_oler_conjecture_R1_H3_R3
