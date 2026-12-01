import RamseySpan
import RamseyLogic

namespace RamseyMask
open RamseyLogic RamseyRUP

def opposite (i : Nat) : Nat := if i%2=0 then i+1 else i-1

def trueLit (a : Nat → Bool) (i : Nat) : Prop := a (i/2) = decide (i%2=1)

private theorem flip_false (a : Nat → Bool) (i : Nat) (h : trueLit a i) :
    ¬trueLit a (opposite i) := by
  by_cases he : i%2=0
  · have h1 : (i+1)%2=1 := by omega
    have h2 : (i+1)/2=i/2 := by omega
    simp [trueLit, he] at h
    simp [trueLit, opposite, he, h1, h2,h]
  · have h1 : (i-1)%2=0 := by omega
    have h2 : (i-1)/2=i/2 := by omega
    have h3 : i%2=1 := by omega
    simp [trueLit,h3] at h
    simp [trueLit,opposite,he,h1,h2,h]

def models (a : Nat → Bool) (c : Nat) : Prop :=
  ∃ i, c.testBit i = true ∧ trueLit a i

private def deadMask (a : Nat → Bool) (d : Nat) :=
  ∀ i, d.testBit i = true → ¬trueLit a i

private def propagate (dead : Nat) : List Nat → Bool
  | [] => false
  | c :: cs =>
    let left := c ^^^ (c &&& dead)
    if left = 0 then true
    else
      let k := left.log2
      if left = 2^k then propagate (dead ||| (2^(opposite k))) cs else false

private theorem propagate_sound (a : Nat → Bool) (cs : List Nat) (d : Nat)
    (hh : propagate d cs = true) (hd : deadMask a d) (hc : ∀ c∈cs, models a c) : False := by
  induction cs generalizing d with
  | nil => simp [propagate] at hh
  | cons c cs ih =>
    obtain ⟨k,hk,ht⟩ := hc c (by simp)
    have hf : d.testBit k = false := by
      cases h : d.testBit k
      · rfl
      · exact False.elim (hd k h ht)
    have hk' : (c ^^^ (c &&& d)).testBit k = true := by simp [Nat.testBit_xor, Nat.testBit_and,hk,hf]
    simp only [propagate] at hh
    split at hh
    next he => rw [he] at hk'; simp at hk'
    next hn =>
      split at hh
      next he =>
        rw [he, Nat.testBit_two_pow] at hk'
        have hk'' := of_decide_eq_true hk'
        apply ih _ hh
        · intro t ht'
          simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at ht'
          rcases ht' with ht'|ht'
          · exact hd _ ht'
          · rw [← ht', hk'']; exact flip_false a k ht
        · intro x hx; exact hc _ (by simp [hx])
      next => contradiction

def step (cs : Nat → Nat) (i : Nat) (hs : List Nat) : Bool :=
  hs.all (· < i) && propagate (cs i) (hs.map cs)

theorem step_sound (a : Nat → Bool) (cs : Nat → Nat) (i : Nat) (hs : List Nat)
    (h : step cs i hs = true) (hp : ∀ j < i, models a (cs j)) : models a (cs i) := by
  apply Classical.byContradiction
  intro hn
  simp only [step, Bool.and_eq_true] at h
  apply propagate_sound a _ _ h.2
  · intro k hk htk; exact hn ⟨k,hk,htk⟩
  · intro x hx; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact hp _ (by simpa using List.all_eq_true.mp h.1 _ hj)

def index (l : Nat × Bool) : Nat := 2*l.1 + l.2.toNat

def encode : CNF.Clause Nat → Nat
  | [] => 0
  | l::ls => (2^(index l)) ||| encode ls

private theorem enc_mem (c : CNF.Clause Nat) (l : Nat × Bool) (h : l∈c) : (encode c).testBit (index l) = true := by
  induction c with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with h|h
    · subst x; simp [encode,Nat.testBit_or]
    · simp [encode,Nat.testBit_or,ih h]

theorem refutation (f : CNF Nat) (cs : Nat → Nat) (hs : Nat → List Nat)
    (first last : Nat) (hfirst : first=f.clauses.size)
    (hi : ∀ i, i<first → cs i = encode f.clauses[i]!)
    (hzero : cs last=0)
    (hq : span (fun i => step cs i (hs i)) first (last+1)) : f.Unsat := by
  intro a
  cases he : f.eval a with
  | false => rfl
  | true =>
    have allSat : ∀ i, i≤last → models a (cs i) := by
      intro i
      induction i using Nat.strongRecOn with
      | ind i ih =>
        intro hl
        by_cases hf : i<first
        · rw [hi i hf]
          have hii : i<f.clauses.size := by omega
          obtain ⟨l,hm,hv⟩ := List.any_eq_true.mp (Array.all_eq_true.mp he i hii)
          refine ⟨index l, enc_mem _ _ (by simpa [getElem!_pos,hii] using hm), ?_⟩
          obtain ⟨j,b⟩ := l
          cases b <;> simpa [trueLit,index,show (2*j+1)/2=j by omega] using hv
        · exact step_sound a cs i (hs i) (hq _ (by omega) (by omega)) (fun j hj => ih _ hj (by omega))
    obtain ⟨k,hk,_⟩ := allSat last (by omega)
    simp [hzero] at hk

end RamseyMask
