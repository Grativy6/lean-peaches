import ExchangeRule

noncomputable section
namespace Signal
open Window.Spill

abbrev Hint := Nat → Bool
abbrev Tag := Bool → Nat → Nat
def use (h : Hint) (f : Tag) : Code := fun k => f (h k)
def bounded (m : Nat) (f : Tag) := ∀ c b,f c b<m
def repeats (p : Nat) (f : Tag) := ∀ c b,f c (b+p)=f c b
def may (u : Info) (h : Hint) (m : Nat) := ∃ f,bounded m f ∧ answers u (use h f)
def clock (u : Info) (h : Hint) (m p : Nat) :=
  ∃ f,bounded m f ∧ answers u (use h f) ∧ repeats p f
def shared (m : Nat) :=
  ∃ g : Nat → Nat,(∀ b,g b<m) ∧ answers known (fun _ => g)
def input (h : Hint) := h 11≠h 46 ∨ (h 11≠h 14 ∧ h 11≠h 29)
def plain (h : Hint) := h 11≠h 14 ∧ h 27≠h 29 ∧ h 91≠h 123
def repeatable (h : Hint) := plain h ∧ h 14≠h 46
def economical (h : Hint) := repeatable h ∧ h 14≠h 91
def whereAt (h : Hint) (k : Nat) := xor (h k) (h 11)
def layout (r s t u v w : Bool) : Hint
  | 14 => r
  | 27 => s
  | 29 => t
  | 46 => u
  | 91 => v
  | 123 => w
  | _ => false
def shape (h : Hint) := layout (whereAt h 14) (whereAt h 27) (whereAt h 29)
  (whereAt h 46) (whereAt h 91) (whereAt h 123)
def change (h : Hint) (f : Tag) : Tag := fun c => f (xor c (h 11))

variable {u : Info} {h : Hint} {f : Tag} {m n p : Nat}

theorem repr (h : Hint) {k} (K : seven k) : shape h k=whereAt h k := by
  rcases K with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change false=xor (h 11) (h 11)
    cases h 11 <;> rfl
  all_goals rfl

theorem switch (A : answers u (use (shape h) f)) : answers u (use h (change h f)) := by
  obtain ⟨g,G⟩ := A
  refine ⟨g,?_⟩
  intro k K b j
  specialize G k K b j
  unfold use at G
  rw [repr h K] at G
  exact G

theorem pull (A : may u (shape h) m) : may u h m := by
  obtain ⟨f,B,T⟩ := A
  exact ⟨_,fun _ _ => B _ _,switch T⟩

theorem roll (A : clock u (shape h) m p) : clock u h m p := by
  obtain ⟨f,B,T,M⟩ := A
  exact ⟨_,fun _ _ => B _ _,switch T,fun _ _ => M _ _⟩

theorem may_more (A : may u h m) (L : m≤n) : may u h n := by
  obtain ⟨f,B,T⟩ := A
  exact ⟨f,fun _ _ => Nat.lt_of_lt_of_le (B _ _) L,T⟩

theorem has_clock (A : clock u h m p) : may u h m := by
  obtain ⟨f,B,T,_⟩ := A
  exact ⟨f,B,T⟩

def ternary : Code := fun _ b => b%3
theorem shared_works : answers known ternary := direct (by decide +kernel)

theorem to_original (H : shared m) : Window.Spill.sufficient m := by
  obtain ⟨g,B,G,R⟩ := H
  refine ⟨fun b => ⟨g b,B b⟩,?_⟩
  intro k K
  exact ⟨fun n a => G k n a.val,fun b j => R k K b j⟩

theorem width (m : Nat) : shared m ↔ 3≤m := by
  refine ⟨fun H => (exact_width _).mp (to_original H),?_⟩
  exact fun M => ⟨fun b => b%3,fun b => Nat.lt_of_lt_of_le (Nat.mod_lt b (by decide : 0<3)) M,shared_works⟩

theorem need {g : Code} (A : answers u g) {k i t j : Nat}
    (E : ((k,i),(t,j))∈wires) (I : u k=u t) : g k i ≠ g t j := (necessary A).1 _ _ E I

def two (h : Hint) : Tag := fun c b =>
  if c=h 46 then if c=h 11 then (b+(if b<11 then 0 else 1))%2
                 else ((b+1)/2)%2
  else b%2

theorem two_size (h : Hint) : bounded 2 (two h) := by
  intro c b
  unfold two
  split_ifs <;> omega

theorem two_checks : ∀ r s t u v w : Bool,
    (u=true ∨ (r=true ∧ t=true)) →
    verify known (use (layout r s t u v w) (two (layout r s t u v w)))=true := by
  decide +kernel

theorem useful (I : input h) : may known h 2 := by
  apply pull
  refine ⟨two (shape h),two_size _,direct (two_checks _ _ _ _ _ _ ?_)⟩
  unfold input at I
  unfold whereAt
  revert I
  cases h 11 <;> cases h 14 <;> cases h 29 <;> cases h 46 <;> decide

theorem need_input (H : may known h 2) : input h := by
  obtain ⟨f,B,A⟩ := H
  have U := need A (k:=11) (t:=11) (i:=9) (j:=10) (by decide) rfl
  have V := need A (k:=46) (t:=46) (i:=9) (j:=11) (by decide) rfl
  have X := need A (k:=14) (t:=14) (i:=10) (j:=11) (by decide) rfl
  have Y := need A (k:=29) (t:=29) (i:=10) (j:=11) (by decide) rfl
  unfold use at U V X Y
  have a := B (h 11) 9
  have b := B (h 11) 10
  have c := B (h 11) 11
  by_cases D : h 11=h 46
  · rw [←D] at V
    right
    constructor
    · intro E;rw [←E] at X;omega
    · intro E;rw [←E] at Y;omega
  exact Or.inl D

theorem one_bit (h : Hint) : may known h 2 ↔ input h := ⟨need_input,useful⟩

theorem known_floor (H : may known h m) : 2≤m := by
  obtain ⟨f,B,A⟩ := H
  have U := need A (k:=11) (t:=11) (i:=9) (j:=10) (by decide) rfl
  unfold use at U
  have a := B (h 11) 9
  have b := B (h 11) 10
  omega

theorem known_exact (h : Hint) (m : Nat) : may known h m ↔ (2≤m ∧ input h) ∨ 3≤m := by
  constructor
  · intro A
    have L := known_floor A
    by_cases K : 3≤m
    · exact .inr K
    rw [show m=2 by omega] at A
    exact .inl ⟨L,need_input A⟩
  · rintro (⟨M,I⟩|M)
    · exact may_more (useful I) M
    obtain ⟨g,B,T⟩ := (width _).mpr M
    exact ⟨fun _ => g,fun _ => B,T⟩

end Signal
