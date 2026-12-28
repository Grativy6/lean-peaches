import Hint

noncomputable section
namespace Signal

theorem needed {h m} (H : may hidden h m) : plain h ∧ 3≤m := by
  obtain ⟨f,B,T⟩ := H
  have C := need T (k:=11) (t:=14) (i:=1) (j:=1) (by decide) rfl
  have D := need T (k:=27) (t:=29) (i:=1) (j:=1) (by decide) rfl
  have E := need T (k:=91) (t:=123) (i:=0) (j:=0) (by decide) rfl
  have A := need T (k:=14) (t:=14) (i:=10) (j:=11) (by decide) rfl
  have X := need T (k:=14) (t:=91) (i:=10) (j:=1) (by decide) rfl
  have Y := need T (k:=14) (t:=91) (i:=11) (j:=1) (by decide) rfl
  unfold use at C D E A X Y
  constructor
  · exact ⟨fun h => C (by rw [h]),fun h => D (by rw [h]),fun h => E (by rw [h])⟩
  have a := B (h 14) 10
  have b := B (h 14) 11
  have c := B (h 91) 1
  omega

def form (s u v : Bool) := layout true s (!s) u v (!v)
theorem normal {h} (H : plain h) :
    shape h=form (whereAt h 27) (whereAt h 46) (whereAt h 91) := by
  have first (a b : Bool) (e : a≠b) : xor b a=true := by revert e;cases a <;> cases b <;> decide
  have flip : ∀ a b c : Bool, a≠b → xor b c= !(xor a c) := by decide
  unfold shape form whereAt
  rw [first _ _ H.1,flip _ _ _ H.2.1,flip _ _ _ H.2.2]

def chart : Bool → Bool → Bool → List Nat
  | false,false,false => [1,0,0,0,0,1,1,0,0,1,2,0,1,0]
  | false,false,true => [0,1,0,0,0,1,1,0,0,1,1,2,2,1]
  | false,true,false => [1,1,0,0,0,1,1,0,0,1,2,0,1,0]
  | false,true,true => [0,0,0,0,0,1,1,0,0,1,1,2,2,0]
  | true,false,false => [0,0,0,0,0,1,1,0,0,1,0,1,0,1]
  | true,false,true => [1,1,0,0,0,1,1,0,1,0,2,1,0,2]
  | true,true,false => [0,1,0,0,0,1,1,0,0,1,0,1,0,1]
  | true,true,true => [1,0,0,0,0,1,1,0,1,0,2,1,1,2]

def label (u v c : Bool) (i : Nat) := (chart u v c)[i]?.getD 0 % 3
def table (u v : Bool) : Tag :=
  fun c b => label u v c (if b<12 then b else 12+b%2)

theorem safe (s u v : Bool) : answers hidden (use (form s u v) (table u v)) := by
  apply good
  · exact (by decide +kernel : ∀ a b c, verify hidden (use (form a b c) (table b c))=true) s u v
  intro b L _
  change table u v true b≠table u v u 1
  have t : ∀ x y : Bool, ∀ i : Fin 2, label x y true (12+i.val)≠label x y x 1 := by decide +kernel
  unfold table
  rw [ite_eq_right (by omega : ¬b<12)]
  exact t u v ⟨b%2,by omega⟩

theorem hidden_exact (h : Hint) (m : Nat) : may hidden h m ↔ plain h ∧ 3≤m := by
  refine ⟨needed,?_⟩
  rintro ⟨A,B⟩
  apply pull
  rw [normal A]
  exact ⟨_,fun _ _ => Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0<3)) B,safe _ _ _⟩

end Signal
