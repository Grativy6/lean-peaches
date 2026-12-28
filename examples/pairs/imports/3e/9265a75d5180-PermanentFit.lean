import Twenty
namespace Twenty
open Window.Address

def within (l : Panel) (w : Nat) := ∀ i∈l,i<w
def fresh (a : Edge) :=
  test 17 a && decide (a.1%256∈addresses) && decide (a.2%256∈addresses)

theorem late {x : Nat} (d N : Nat) (X : pass 17 x) (T : x%256∈addresses) :
    ∃ z,N≤z ∧ pass d z ∧ z%256=x%256 ∧ seen 10 27 15 z=seen 10 27 15 x := by
  obtain ⟨z,Z,H,C⟩ := recurring T (max d 17) N
  have A : Decides 10 27 17 7 16 0 := (stairs20 (by decide) 7 16 0).mpr (by decide)
  have B := A z x (Nat.zero_le _) (Nat.zero_le _) (reduce (le_max_right _ _) H) X
    (digit_address resolves20 (i:=7) C)
  exact ⟨z,Z,reduce (le_max_left _ _) H,C,digit_address resolves20 B⟩

variable {d N w b : Nat} {l : Panel}

theorem persistent {x y : Nat} (G : good d N l) (L : w≤15) (B : within l w)
    (T : fresh (x,y)=true) :
    ∃ i∈l,i<w ∧ (mask w (x,y)).testBit i=true := by
  simp only [fresh,test,Bool.and_eq_true,decide_eq_true_eq,checked,Bool.not_eq_true',
    beq_eq_false_iff_ne] at T
  obtain ⟨⟨⟨⟨X,Y⟩,E⟩,J⟩,K⟩ := T
  obtain ⟨a,A,Q,U,S⟩ := late d N X J
  obtain ⟨z,F,R,V,H⟩ := late d N Y K
  by_contra W
  have Z : equal l a z := by
    intro i I
    have B' := B i I
    have E' : bit x i=bit y i := by
      by_contra M
      rw [digit x B',digit y B'] at M
      exact W ⟨i,I,B',by rw [mask,actual,actual,bit_diff];exact M⟩
    have C : i<15 := by omega
    rw [digit x C,digit y C] at E'
    rw [digit a C,digit z C,S,H,E']
  have P : a%256=z%256 := clip (G _ _ A F Q R Z) (le_max_left 8 (d-1))
  exact E (U.symm.trans (P.trans V))

def clearBit (x i : Nat) := if x.testBit i then x ^^^ (2^i) else x
theorem clear_off (x : Nat) {i j : Nat} (N : i≠j) :
    (clearBit x i).testBit j=x.testBit j := by
  unfold clearBit
  split
  · rw [Nat.testBit_xor,Nat.testBit_two_pow_of_ne N]
    simp
  rfl

def forbid (w b : Nat) (es : List Edge) (i : Nat) :=
  !search w b (es.map (fun e => clearBit (mask w e) i))

theorem must {es : List Edge} {i} (G : good d N l) (V : w≤15) (B : within l w)
    (L : l.length≤b) (T : es.all fresh=true) (F : forbid w b es i=true) : i∈l := by
  by_contra I
  rw [forbid,Bool.not_eq_true'] at F
  have M : covers l w (es.map (fun e => clearBit (mask w e) i)) := by
    intro x X
    obtain ⟨⟨a,z⟩,W,rfl⟩ := List.mem_map.mp X
    obtain ⟨j,J,U,C⟩ := persistent (x:=a) (y:=z) G V B (List.all_eq_true.mp T _ W)
    have H : i≠j := fun e => I (e.symm ▸ J)
    exact ⟨j,J,U,by rw [clear_off _ H];exact C⟩
  exact Bool.noConfusion (F.symm.trans (necessary L M))

theorem more {l' : Panel} (I : l ⊆ l') (G : good d N l) : good d N l' :=
  fun x y X Y A B E => G x y X Y A B (fun i J => E i (I J))

end Twenty
