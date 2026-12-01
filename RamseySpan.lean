import Init

namespace RamseyRUP

def span (p : Nat → Bool) (lo hi : Nat) : Prop :=
  ∀ i, lo ≤ i → i < hi → p i = true

theorem verified_run (p : Nat → Bool) (lo hi : Nat)
    (check : (List.range (hi-lo)).all (fun j => p (lo+j)) = true) : span p lo hi := by
  intro i h1 h2
  have hi' : i-lo ∈ List.range (hi-lo) := by simp; omega
  have good := List.all_eq_true.mp check _ hi'
  simpa [Nat.add_sub_of_le h1] using good

theorem span_join (p : Nat → Bool) {lo mid hi : Nat}
    (h1 : span p lo mid) (h2 : span p mid hi) : span p lo hi := by
  intro i hlow hhi
  by_cases hmm : i<mid
  · exact h1 i hlow hmm
  · exact h2 i (by omega) hhi

end RamseyRUP
