import Tables
namespace Suite
open Trust Warning

-- The first name is stored separately so empty reset episodes cost nothing
-- and are omitted. The tail is in chronological order.
abbrev Edge := Nat × Nat
abbrev Episode := Nat × List Nat
abbrev Plan := List Episode

def transcript (L : Machine) : List Nat → Nat → List Bool
  | [],_ => []
  | z::l,q => L.charge q z :: transcript L l (L.next q z)
def log (n : Nat) (p : Policy) (s : Episode) :=
  transcript (listener n p) (s.1::s.2) 0

-- x,y are the two most recent distinct names, oldest first. Use x=y
-- until a second name appears. warm records a repeated newest letter.
def prevSlot (p : Policy) (x y : Nat) (warm : Bool) :=
  if warm=true ∧ p x y=false then y else x
def focus (n : Nat) (p : Policy) (x y : Nat) (warm : Bool) :=
  slot n (prevSlot p x y warm) y
def out (p : Policy) (x y : Nat) (warm : Bool) (z : Nat) :=
  if z=y then false else if z=x then warm && !(p x y) else true
def records (p : Policy) (x y : Nat) (warm : Bool) : List Nat → List Bool
  | [] => []
  | z::l => out p x y warm z ::
      (if z=y then records p x y true l else records p y z false l)

def taps (x y : Nat) (warm : Bool) : List Nat → List Edge
  | [] => []
  | z::l =>
    if z=y then taps x y true l
    else if z=x ∧ warm=true then (x,y)::taps y z false l else taps y z false l

def tested (s : Episode) := taps s.1 s.1 false s.2
def allTests (s : Plan) := s.flatMap tested
def agreeOn (p q : Policy) (a : List Edge) :=
  ∀ i j, (i,j)∈a → p i j=q i j
def within (n : Nat) (s : Episode) := s.1<n ∧ valid n s.2
def ready (n : Nat) (S : Plan) := ∀ e∈S, within n e
def sameLog (n : Nat) (S : Plan) (p q : Policy) :=
  ∀ e∈S, log n p e=log n q e
def identical (n : Nat) (p q : Policy) :=
  ∀ x y, x<n → y<n → x≠y → p x y=q x y
def covers (n : Nat) (S : Plan) :=
  ∀ x y, x<n → y<n → x≠y → (x,y)∈allTests S
def learns (n : Nat) (S : Plan) := ∀ p q, sameLog n S p q → identical n p q
def detects (n : Nat) (S : Plan) := ∀ p, sameLog n S p keepAll → identical n p keepAll

variable {x y z n : Nat} {p q : Policy} {warm : Bool}

theorem inRange (hx : x<n) (hy : y<n) : prevSlot p x y warm<n := by
  unfold prevSlot;split <;> assumption

theorem output (hx : x<n) (hy : y<n) (p : Policy) (warm : Bool) (z : Nat) :
    (listener n p).charge (focus n p x y warm) z=out p x y warm z := by
  apply Bool.eq_iff_iff.mpr
  unfold focus
  rw [table (inRange hx hy) hy]
  unfold prevSlot out
  cases warm <;> cases a:p x y <;> by_cases u : z=y <;> by_cases v : z=x <;> simp_all

theorem update (hx : x<n) (hy : y<n) (p : Policy) (warm : Bool) (z : Nat) :
    (listener n p).next (focus n p x y warm) z=
    if z=y then focus n p x y true else focus n p y z false := by
  unfold focus
  rw [turn (inRange hx hy) hy]
  by_cases same : z=y
  · subst z
    cases warm <;> cases a:p x y <;> simp [prevSlot,a]
  · simp [same,prevSlot]

theorem follows (n : Nat) (p : Policy) (l : List Nat) (hx : x<n) (hy : y<n)
    (warm : Bool) (v : valid n l) :
    transcript (listener n p) l (focus n p x y warm)=records p x y warm l := by
  induction l generalizing x y warm with
  | nil => rfl
  | cons z l ih =>
    have hz := v z (by simp)
    have vl : valid n l := fun i hi => v i (List.mem_cons_of_mem _ hi)
    rw [transcript,records,output hx hy,update hx hy]
    split
    · rw [ih hx hy true vl]
    · rw [ih hy hz false vl]

theorem first (p : Policy) (s : Episode) (h : within n s) :
    log n p s=true::records p s.1 s.1 false s.2 := by
  change true::transcript (listener n p) s.2 (focus n p s.1 s.1 false)=_
  rw [follows n p _ h.1 h.1 false h.2]

theorem tapped (p q : Policy) (x y : Nat) (b : Bool) (l : List Nat) :
    records p x y b l=records q x y b l ↔ agreeOn p q (taps x y b l) := by
  induction l generalizing x y b with
  | nil => simp [records,taps,agreeOn]
  | cons z l ih =>
    have add : ∀ a, agreeOn p q ((x,y)::a) ↔ p x y=q x y ∧ agreeOn p q a := by
      intro a;constructor
      · intro ok;exact ⟨ok _ _ (by simp),fun i j u => ok i j (List.mem_cons_of_mem _ u)⟩
      · rintro ⟨h,g⟩ i j u
        rcases List.mem_cons.mp u with eq|mem
        · cases eq;exact h
        · exact g i j mem
    by_cases same : z=y
    · subst z;simp [records,out,taps,ih]
    · by_cases hit : z=x
      · subst z;cases b <;> simp [records,out,taps,same,ih,add]
      · simp [records,out,taps,same,hit,ih]

theorem observation (S : Plan) (valid : ready n S) (p q : Policy) :
    sameLog n S p q ↔ agreeOn p q (allTests S) := by
  have localLaw : ∀ s∈S, log n p s=log n q s ↔ agreeOn p q (tested s) := by
    intro s hs
    rw [first p s (valid _ hs),first q s (valid _ hs),List.cons.injEq]
    simp only [true_and,tapped,tested]
  constructor
  · intro eq i j mem
    obtain ⟨s,hs,u⟩ := List.mem_flatMap.mp mem
    exact ((localLaw s hs).mp (eq s hs)) i j u
  · intro ok e he
    apply (localLaw e he).mpr
    exact fun i j u => ok i j (List.mem_flatMap.mpr ⟨e,he,u⟩)

theorem complete (S : Plan) (valid : ready n S) :
    (learns n S ↔ covers n S) ∧ (detects n S ↔ covers n S) := by
  have enough : covers n S → learns n S := by
    intro cover p q seen x y hx hy ne
    exact (observation S valid p q).mp seen _ _ (cover _ _ hx hy ne)
  have need : detects n S → covers n S := by
    intro sound x y hx hy ne
    let p : Policy := fun i j => decide ((i,j)≠(x,y))
    apply Classical.byContradiction
    intro missed
    have eq : sameLog n S p keepAll := by
      apply (observation S valid _ _).mpr
      intro i j mem
      have h : (i,j)≠(x,y) := by intro same;rw [same] at mem;contradiction
      exact decide_eq_true h
    have := sound p eq _ _ hx hy ne
    simp [p,keepAll] at this
  exact ⟨⟨fun f => need (fun p => f p keepAll),enough⟩,
    ⟨need,fun cover p => enough cover p keepAll⟩⟩
end Suite
