import Mathlib.Combinatorics.SimpleGraph.Metric

namespace IsometricRamsey

/-- Three successive edges give a shortest path if the endpoints differ, are
nonadjacent, and have no common neighbor. All distances are in the full graph. -/
theorem distance_three {V : Type*} {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hne : a ≠ d) (hnadj : ¬ G.Adj a d) (hncommon : ∀ z, ¬ (G.Adj a z ∧ G.Adj z d)) :
    G.dist a d = 3 := by
  let w : G.Walk a d := .cons hab (.cons hbc (.cons hcd .nil))
  have hlen : w.length = 3 := rfl
  have upper := SimpleGraph.dist_le w
  rw [hlen] at upper
  have empty : G.commonNeighbors a d = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨haz, hdz⟩ := G.mem_commonNeighbors.mp hz
    exact hncommon z ⟨haz, hdz.symm⟩
  have lower := SimpleGraph.two_lt_edist_iff.mpr ⟨hne, hnadj, empty⟩
  have connected : G.Reachable a d := ⟨w⟩
  rw [← connected.coe_dist_eq_edist] at lower
  have lowerNat : 2 < G.dist a d := by exact_mod_cast lower
  omega

/-- An adjacency table and an orientation certificate give the same result in
Mathlib's graph metric. The expression for an orientation matches the statement
submitted to Left to Solve. -/
theorem graph_of_orientation_certificate {n : ℕ} (adj : Fin n → Fin n → Bool)
    (sym : ∀ u v, adj u v = adj v u) (irrefl : ∀ u, adj u u = false)
    (cert : ∀ D : Fin n → Fin n → Prop,
      (∀ u v, adj u v = true → D u v ∨ D v u) →
      ∃ a b c d, D a b ∧ D b c ∧ D c d ∧ a ≠ d ∧ adj a d = false ∧
        ∀ w, ¬ (adj a w = true ∧ adj w d = true)) :
    ∃ G : SimpleGraph (Fin n), ∀ D : Fin n → Fin n → Prop,
      ((∀ u v, D u v → G.Adj u v) ∧ ∀ u v, G.Adj u v → (D u v ↔ ¬ D v u)) →
      ∃ a b c d, D a b ∧ D b c ∧ D c d ∧ G.dist a d = 3 := by
  let G : SimpleGraph (Fin n) := {
    Adj := fun u v => adj u v = true
    symm := ⟨fun u v h => (sym u v).symm.trans h⟩
    loopless := ⟨fun u h => by simp [irrefl u] at h⟩ }
  refine ⟨G, ?_⟩
  intro D hD
  have total : ∀ u v, adj u v = true → D u v ∨ D v u := by
    classical
    intro u v huv
    by_cases hf : D u v
    · exact Or.inl hf
    · right
      by_contra hr
      exact hf ((hD.2 u v huv).mpr hr)
  obtain ⟨a, b, c, d, hab, hbc, hcd, hne, hfar, hcommon⟩ := cert D total
  have hnadj : ¬ G.Adj a d := by
    change ¬ adj a d = true
    simp [hfar]
  exact ⟨a, b, c, d, hab, hbc, hcd,
    distance_three (G := G) (hD.1 a b hab) (hD.1 b c hbc) (hD.1 c d hcd)
      hne hnadj hcommon⟩

end IsometricRamsey
