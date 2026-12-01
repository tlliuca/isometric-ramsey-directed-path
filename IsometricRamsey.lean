import IsometricRamsey.Distance
import RamseyMaskCertificate
import RamseyGeometry

namespace IsometricRamsey

/-- Every orientation of an explicit graph of order 25 contains a directed
three-edge walk whose endpoints are three edges apart in the undirected graph. -/
theorem bound_twenty_five :
    ∃ G : SimpleGraph (Fin 25), ∀ D : Fin 25 → Fin 25 → Prop,
      ((∀ u v, D u v → G.Adj u v) ∧ ∀ u v, G.Adj u v → (D u v ↔ ¬ D v u)) →
      ∃ a b c d, D a b ∧ D b c ∧ D c d ∧ G.dist a d = 3 :=
  graph_of_orientation_certificate RamseyGeometry.edgeB RamseyGeometry.edgeB_symm
    RamseyGeometry.edgeB_irrefl (RamseyGeometry.directed_geodesic RamseyCertificate.noAvoiding)

end IsometricRamsey
