import OpenDraw
import BlindReview

namespace TwoDesks
open OpenDraw

abbrev Code := Nat → Nat
def vote (N k t : Nat) (c : Code) : Prop :=
  ∃ f : Nat → Record Nat → Bool, ∀ i < N, ∀ b v,
    Admits (wheel N k t i) t b v → f (c i) v = b
def clash (N k t i j : Nat) :=
  ∃ v, Admits (wheel N k t i) t true v ∧ Admits (wheel N k t j) t false v

def tight (N h : Nat) (c : Code) :=
  ∀ i j, i < j → j < N → c i = c j → j-i < h ∨ N+i-j < h
def apart (N h : Nat) (c : Code) :=
  ∀ i j, i < j → j < N → c i = c j → h ≤ j-i ∧ h ≤ N+i-j
def seating (N r : Nat) (c : Code) :=
  ∃ b : Fin N → Nat, ∃ check : Nat → Nat → Bool,
    BlindReview.Exact r (fun i => c i.val) b check
def separates (N : Nat) (a b : Code) :=
  ∀ i j, i < N → j < N → a i = a j → b i = b j → i = j

variable {N k t i j r : Nat} {a b : Code}

theorem crossed (room : k+t < N) (pos : 0 < k) (hi : i < N) (hj : j < N) :
    clash N k t i j ↔
    0 < dist N i j ∧ dist N i j ≤ k+t ∧ 0 < dist N j i ∧ dist N j i ≤ k+t := by
  unfold clash
  rw [pair_iff,hides_clockwise room pos hi hj,hides_clockwise room pos hj hi,and_assoc]

theorem vote_iff (room : k+t < N) (pos : 0 < k) :
    vote N k t a ↔ tight N (N-(k+t)) a := by
  classical
  constructor
  · rintro ⟨f,ok⟩ i j lt jn same
    have bad : ¬clash N k t i j := by
      rintro ⟨v,p,q⟩
      have y := ok i (by omega) _ v p
      rw [same,ok j jn false v q] at y
      contradiction
    rw [crossed room pos (by omega) jn] at bad
    unfold dist at bad
    split at bad <;> split at bad <;> omega
  · intro narrow
    refine ⟨fun u v => decide (∃ i < N, a i = u ∧ Admits (wheel N k t i) t true v),?_⟩
    intro j hj d v h
    cases d with
    | true => exact decide_eq_true ⟨j,hj,rfl,h⟩
    | false =>
      apply decide_eq_false
      rintro ⟨i,hi,e,x⟩
      have both := (crossed room pos hi hj).mp ⟨v,x,h⟩
      have l : i < j → j-i < N-(k+t) ∨ N+i-j < N-(k+t) := fun p => narrow i j p hj e
      have m : j < i → i-j < N-(k+t) ∨ N+j-i < N-(k+t) := fun p => narrow j i p hi e.symm
      unfold dist at both
      split at both <;> split at both <;> omega

theorem seating_iff (_ : r ≤ N) :
    seating N r b ↔ apart N (N+1-r) b := by
  constructor
  · rintro ⟨c,g,h⟩ i j lt jn e
    exact (BlindReview.spacing h).1 ⟨i,by omega⟩ ⟨j,jn⟩ lt e
  · intro h
    refine ⟨fun i => b i.val,fun x y => decide (x=y),?_⟩
    exact BlindReview.compare_spaced (c := fun i : Fin N => b i.val)
      (fun i j lt e => h i.val j.val lt j.isLt e)

theorem joint (room : k+t < N) (pos : 0 < k) (v : vote N k t a)
    (s : seating N (k+t+1) b) : separates N a b := by
  have x := (vote_iff room pos).mp v
  have y := (seating_iff room).mp s
  intro i j hi hj e f
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · have := x i j lt hj e
    have := y i j lt hj f
    omega
  · exact eq
  · have := x j i gt hi e.symm
    have := y j i gt hi f.symm
    omega

theorem shared (room : k+t < N) (pos : 0 < k) :
    (vote N k t a ∧ seating N (k+t+1) a) ↔ separates N a a := by
  refine ⟨fun ⟨v,s⟩ => joint room pos v s,fun h => ?_⟩
  constructor
  · apply (vote_iff room pos).mpr
    intro i j l w e
    exact (Nat.ne_of_lt l (h i j (by omega) w e e)).elim
  · apply (seating_iff room).mpr
    intro i j l w e
    exact (Nat.ne_of_lt l (h i j (by omega) w e e)).elim
end TwoDesks
