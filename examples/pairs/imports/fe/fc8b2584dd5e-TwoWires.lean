import ShortClock

noncomputable section
namespace Signal
open Window.Spill

def raw (i k : Nat) := k/2^i%2==1
abbrev Logic := Bool → Bool → Bool
def pick (g : Logic) (i j : Nat) : Hint := fun k => g (raw i k) (raw j k)
def guide := pick xor 2 5
def same (h : Hint) := ∀ k,seven k → whereAt h k=guide k
def uniqueTruth (g : Logic) := ∀ a b,g a b=xor (xor a b) (g false false)

theorem common (h : Hint) : input h ∧ economical h ↔ same h := by
  have binary : ∀ a b c d e t u : Bool,
      ((a≠e ∨ (a≠b ∧ a≠d)) ∧ (((a≠b ∧ c≠d ∧ t≠u) ∧ b≠e) ∧ b≠t)) ↔
      (xor b a=true ∧ xor c a=false ∧ xor d a=true ∧ xor e a=false ∧
        xor t a=false ∧ xor u a=true) := by
    intro a b
    cases a <;> cases b <;> decide +kernel
  unfold input economical repeatable plain
  rw [binary]
  constructor
  · rintro ⟨b,c,d,e,t,u⟩ k (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    · change xor (h 11) (h 11)=false
      cases h 11 <;> rfl
    · exact b
    · exact d
    · exact e
    · exact c
    · exact t
    · exact u
  · intro H
    exact ⟨H 14 (by unfold seven;decide), H 27 (by unfold seven;decide),
      H 29 (by unfold seven;decide),H 46 (by unfold seven;decide),
      H 91 (by unfold seven;decide),H 123 (by unfold seven;decide)⟩

theorem both_uses (h : Hint) : may known h 2 ∧ cycling h 3 ↔ same h := by
  rw [one_bit,period_price,←common]
  simp

theorem exact_hint : same guide := by
  intro k _
  change xor (guide k) false=guide k
  cases guide k <;> rfl

def apart (i j k l : Nat) := raw i k≠raw i l ∨ raw j k≠raw j l
def screen (i j : Nat) := apart i j 11 14 ∧ apart i j 27 29 ∧ apart i j 91 123
instance (i j : Nat) : Decidable (screen i j) := by unfold screen apart;infer_instance

theorem separates {g : Logic} {i j k l} (F : pick g i j k≠pick g i j l) : apart i j k l := by
  unfold pick at F
  by_cases E : raw i k=raw i l
  · exact .inr (fun D => F (by rw [D,E]))
  exact .inl E

theorem trim (i k : Nat) (H : k<128) : raw i k=raw (min i 7) k := by
  rcases Nat.le_total i 7 with L | L
  · rw [min_eq_left L]
  rw [min_eq_right L]
  have M : 128≤2^i := Nat.pow_le_pow_right (by decide : 0<2) L
  unfold raw
  rw [Nat.div_eq_of_lt (show k<2^i by omega),Nat.div_eq_of_lt (show k<2^7 from H)]

theorem positions {g : Logic} {i j} (L : i≤j) (P : plain (pick g i j)) : i=2 ∧ j=5 := by
  have G : screen i j := ⟨separates P.1,separates P.2.1,separates P.2.2⟩
  have V : ∀ a b : Fin 8, a.val≤b.val → screen a.val b.val → a.val=2 ∧ b.val=5 :=
    by decide +kernel
  have eq (k l : Nat) (U : k<128) (T : l<128) : apart i j k l ↔ apart (min i 7) (min j 7) k l := by
    unfold apart
    rw [trim i k U,trim i l T,trim j k U,trim j l T]
  unfold screen at G
  rw [eq 11 14 (by decide) (by decide),eq 27 29 (by decide) (by decide),
      eq 91 123 (by decide) (by decide)] at G
  have D : min i 7=2 ∧ min j 7=5 := V ⟨min i 7,by omega⟩ ⟨min j 7,by omega⟩ (by simp;omega) G
  omega

theorem raw_known (i : Nat) : may known (raw i) 2 ↔ i=0 ∨ i=2 ∨ i=5 := by
  rw [one_bit]
  by_cases L : 7 ≤ i
  · unfold input
    rw [trim i 11 (by decide),trim i 14 (by decide),trim i 29 (by decide),trim i 46 (by decide),min_eq_right L]
    change ((false:Bool)≠false ∨ (false≠false ∧ false≠false)) ↔ (i=0 ∨ i=2 ∨ i=5)
    simp;omega
  interval_cases i <;> unfold input <;> decide

theorem raw_hidden (i m : Nat) : ¬may hidden (raw i) m := by
  intro H
  have P := positions (g:=fun a _ => a) (Nat.le_refl i) (needed H).1
  omega

theorem logic {g : Logic} (T : repeatable (pick g 2 5)) : uniqueTruth g := by
  have A : g false false≠g true false := T.1.1
  have C : g false false≠g false true := T.1.2.2
  have D : g true false≠g true true := T.2
  intro a b
  cases a <;> cases b <;> revert A C D <;>
    cases g false false <;> cases g true false <;> cases g false true <;> cases g true true <;> decide

theorem true_hint {g : Logic} (G : uniqueTruth g) : same (pick g 2 5) := by
  intro k _
  change xor (g (raw 2 k) (raw 5 k)) (g false false)=xor (raw 2 k) (raw 5 k)
  rw [G (raw 2 k) (raw 5 k)]
  cases raw 2 k <;> cases raw 5 k <;> cases g false false <;> rfl

theorem pair_rule (g : Logic) (i j : Nat) (I : i≤j) :
    (∃ m,cycling (pick g i j) m) ↔ i=2 ∧ j=5 ∧ uniqueTruth g := by
  constructor
  · rintro ⟨m,T⟩
    have A : repeatable (pick g i j) := ((period_price _ _).mp T).elim
      (fun H => H.1.1) (fun H => H.1)
    obtain ⟨rfl,rfl⟩ := positions I A.1
    exact ⟨rfl,rfl,logic A⟩
  · rintro ⟨rfl,rfl,U⟩
    exact ⟨3,((both_uses _).mpr (true_hint U)).2⟩

end Signal
