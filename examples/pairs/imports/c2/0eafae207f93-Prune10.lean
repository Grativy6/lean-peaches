import Score10
namespace Window.Digit

def words (q h : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => (1 <<< ((h+x)%q)) ||| words q h xs

def pair (q : ℕ) (xs : List ℕ) (i j : ℕ) :=
  (words q i xs &&& words q j xs) == 0

def triple (q : ℕ) (xs : List ℕ) (i j k : ℕ) :=
  let a := words q i xs
  let b := words q j xs
  let c := words q k xs
  (a &&& b) ||| ((a ||| b) &&& c) == 0

def stepR (q a c r : ℕ) := pair q [0,a,c,r] c (a+r)
def stepS (q a c r s : ℕ) :=
  let xs := [0,a,c,r,s]
  pair q xs c (a+r) && pair q xs a (c+s)
def stepB (q a c r s b : ℕ) :=
  let xs := [0,a,c,r,s,b]
  triple q xs c (a+r) (b+s) && pair q xs a (c+s)
def stepD (q a c r s b d : ℕ) :=
  let xs := [0,a,c,r,s,b,d]
  triple q xs c (a+r) (b+s) && triple q xs a (c+s) (d+r)

-- With fewer than 19 states it suffices to require phases 2, 8 and 4.
-- At 19 also require 6, the remaining phase on the no-hint problem.
def finalStep (q a b c d u v : ℕ) :=
  if q<19 then triple q [0,b,d,u,v,c,a] d (b+u) (c+v)
  else stepS q b d u v && stepD q b d u v c a

def otherPair (q a b c d : ℕ) :=
  (List.range q).any (fun u =>
    stepR q b d u && (List.range q).any (fun v =>
      finalStep q a b c d u v))

def attempt (q a : ℕ) :=
  let l := List.range q
  l.any fun c => l.any fun r => stepR q a c r &&
   l.any fun s => stepS q a c r s &&
    l.any fun b => stepB q a c r s b &&
     l.any fun d => stepD q a c r s b d && otherPair q a b c d

def pivots (q : ℕ) := (List.range q).filter (fun a => q%a == 0)
def passed (q : ℕ) := (pivots q).any (attempt q)

theorem bit_iff (q h n : ℕ) (xs : List ℕ) :
    (words q h xs).testBit n=true ↔ ∃ x∈xs,(h+x)%q=n := by
  induction xs with
  | nil => simp [words]
  | cons x s ih =>
    simp only [words,Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    constructor
    · rintro (e|⟨y,m,t⟩)
      · exact ⟨x,Or.inl rfl,e⟩
      · exact ⟨y,Or.inr m,t⟩
    · rintro ⟨y,rfl|m,t⟩
      · exact Or.inl t
      · exact Or.inr ⟨_,m,t⟩

def apart (q : ℕ) (xs : List ℕ) (i j : ℕ) :=
  ∀ x∈xs,∀ y∈xs, (i+x)%q ≠ (j+y)%q

theorem clear (q : ℕ) (xs : List ℕ) (i j : ℕ) (ok : apart q xs i j) :
    words q i xs &&& words q j xs = 0 := by
  apply Nat.eq_of_testBit_eq
  intro n
  rw [Nat.zero_testBit,Nat.testBit_and]
  cases e : (words q i xs).testBit n
  · rfl
  cases f : (words q j xs).testBit n
  · rfl
  obtain ⟨x,a,u⟩ := (bit_iff _ _ _ _).mp e
  obtain ⟨y,b,v⟩ := (bit_iff _ _ _ _).mp f
  exact (ok x a y b (u.trans v.symm)).elim

theorem pair_ok {q xs i j} (h : apart q xs i j) : pair q xs i j=true := by
  rw [pair,clear q xs i j h];rfl

theorem triple_ok {q xs i j k} (a : apart q xs i j) (b : apart q xs i k) (c : apart q xs j k) :
    triple q xs i j k=true := by
  simp only [triple,beq_iff_eq,Nat.or_eq_zero_iff]
  refine ⟨clear _ _ _ _ a,?_⟩
  apply Nat.eq_of_testBit_eq
  intro n
  have u := congrArg (fun z => Nat.testBit z n) (clear _ _ _ _ b)
  have v := congrArg (fun z => Nat.testBit z n) (clear _ _ _ _ c)
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.zero_testBit] at u v ⊢
  cases e : (words q k xs).testBit n <;> simp_all

end Window.Digit
