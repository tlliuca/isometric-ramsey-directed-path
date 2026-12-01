import IsometricRamsey.Distance
import RamseyMaskCertificate
import RamseyGeometry

namespace IsometricRamsey

/-- Every orientation of the order-23 graph obtained by deleting the identity
from the indicated Cayley graph of the symmetric group contains a directed
path whose ends have undirected distance three. -/
theorem bound_twenty_three :
    ∃ G : SimpleGraph (Fin 23), ∀ D : Fin 23 → Fin 23 → Prop,
      ((∀ u v, D u v → G.Adj u v) ∧ ∀ u v, G.Adj u v → (D u v ↔ ¬ D v u)) →
      ∃ a b c d, D a b ∧ D b c ∧ D c d ∧ G.dist a d = 3 :=
  graph_of_orientation_certificate RamseyGeometry.edgeB RamseyGeometry.edgeB_symm
    RamseyGeometry.edgeB_irrefl (RamseyGeometry.directed_geodesic RamseyCertificate.noAvoiding)

end IsometricRamsey
