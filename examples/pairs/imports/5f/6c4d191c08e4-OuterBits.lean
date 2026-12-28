import Panels20
namespace Twenty
open Window.Address

def extent (d : Nat) := 3+d

theorem pad {d x : Nat} (N : Nat) (l : Panel) (D : 6≤d) (X : pass d x) :
    ∃ z, N≤z ∧ pass d z ∧ z%256=x%256 ∧
      ∀ i∈l,bit z i=(seen 10 27 (extent d) x).testBit i := by
  let w := extent d
  let L := max w (l.foldr max 0+1)
  have width : ∀ a : Panel, ∀ i∈a, i≤a.foldr max 0 := by
    intro a
    induction a with
    | nil => simp
    | cons x xs ih =>
      intro i I
      rw [List.foldr_cons]
      rcases List.mem_cons.mp I with rfl|H
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih i H) (Nat.le_max_right _ _)
  have U : w≤L := le_max_left _ _
  have K : seen 10 27 w x < 2^w := below _ _
  have V := Nat.pow_le_pow_right (by decide : 0<2) U
  obtain ⟨z,Z,P,G,S⟩ := continuation (q:=4) (r:=x) (d:=d) resolves20
    (by decide : 2*10<2*2^4) (by unfold w extent;omega) U X
    (Nat.lt_of_lt_of_le K V) (Nat.mod_eq_of_lt K) N
  refine ⟨z,Z,P,clip G (show 8≤1+w by unfold w extent;omega),?_⟩
  intro i I
  have B : i<L := lt_of_lt_of_le (Nat.lt_succ_of_le (width l i I)) (le_max_right _ _)
  rw [digit z B,S]

abbrev Edge := Nat × Nat
def test (d : Nat) (e : Edge) : Bool :=
  allowed d e.1 && allowed d e.2 && !(e.1%256==e.2%256)
def mask (w : Nat) (e : Edge) := short w e.1 ^^^ short w e.2
def covers (l : Panel) (w : Nat) (ms : List Nat) :=
  ∀ x∈ms, ∃ i∈l, i<w ∧ x.testBit i=true

variable {d D N b x y : Nat} {l : Panel}

theorem bit_diff {p q i : Nat} :
    (p ^^^ q).testBit i=true ↔ p.testBit i≠q.testBit i := by
  rw [Nat.testBit_xor]
  cases p.testBit i <;> cases q.testBit i <;> decide

theorem force (G : good d N l) (H : 6≤D) (L : d≤D)
    (T : test D (x,y)=true) :
    ∃ i∈l,i<extent D ∧ (mask (extent D) (x,y)).testBit i=true := by
  simp only [test,Bool.and_eq_true,checked,Bool.not_eq_true',beq_eq_false_iff_ne] at T
  obtain ⟨⟨X,Y⟩,E⟩ := T
  obtain ⟨a,A,V,C,I⟩ := pad N l H X
  obtain ⟨b,B,U,F,J⟩ := pad N l H Y
  by_contra W
  have K : equal l a b := by
    intro i M
    rw [I i M,J i M]
    by_contra Q
    have P : i<extent D := by
      by_contra! Z
      have fallback (x : Nat) : (seen 10 27 (extent D) x).testBit i=false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (below _ _)
          (Nat.pow_le_pow_right (by decide : 0<2) Z))
      rw [fallback,fallback] at Q;contradiction
    exact W ⟨i,M,P,by rw [mask,actual,actual,bit_diff];exact Q⟩
  have R := clip (G a b A B (reduce L V) (reduce L U) K) (le_max_left 8 (d-1))
  exact E (C.symm.trans (R.trans F))

theorem edges {es : List Edge} (G : good d N l) (H : 6≤D) (L : d≤D)
    (T : es.all (test D)=true) : covers l (extent D) (es.map (mask (extent D))) := by
  intro x X
  obtain ⟨⟨a,b⟩,A,rfl⟩ := List.mem_map.mp X
  exact force G H L (List.all_eq_true.mp T _ A)

def search (w : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | 0, _::_ => false
  | b+1, x::xs => (List.range w).any (fun i =>
      if x.testBit i then search w b (xs.filter (fun a => !a.testBit i)) else false)

theorem necessary {w n : Nat} {es : List Nat} (L : l.length≤n) (C : covers l w es) :
    search w n es=true := by
  induction n generalizing l es with
  | zero =>
    cases es with
    | nil => rfl
    | cons x xs =>
      obtain ⟨i,I,_⟩ := C x (by simp)
      have := List.length_pos_of_mem I
      omega
  | succ n ih =>
    cases es with
    | nil => rfl
    | cons x xs =>
      obtain ⟨i,I,W,M⟩ := C x (by simp)
      rw [search,List.any_eq_true]
      refine ⟨i,List.mem_range.mpr W,?_⟩
      rw [ite_eq_left M]
      apply ih (l:=l.erase i)
      · rw [List.length_erase_of_mem I];omega
      intro y Y
      rw [List.mem_filter,Bool.not_eq_true'] at Y
      obtain ⟨j,J,U,V⟩ := C y (List.mem_cons_of_mem _ Y.1)
      have A : j≠i := fun E => by subst j;rw [Y.2] at V;contradiction
      exact ⟨j,(List.mem_erase_of_ne A).mpr J,U,V⟩

def challenge (D n : Nat) (es : List Edge) :=
  es.all (test D) && !search (extent D) n (es.map (mask (extent D)))

theorem fails {n : Nat} {es} (L : 6≤D) (H : challenge D n es=true) (K : d≤D)
    (S : sufficient d N b) : n<b := by
  obtain ⟨l,B,A⟩ := S
  rw [challenge,Bool.and_eq_true,Bool.not_eq_true'] at H
  by_contra! V
  have R := necessary (B.trans V) (edges A L K H.1)
  rw [H.2] at R
  contradiction

end Twenty
