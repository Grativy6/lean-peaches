import Design
namespace Clues
open TwoCovers ThreeCovers

def after (p q : Mask) : Mask := fun j => p j && !q j
def persists (e : Bool) (m h s a : Nat) (p : Mask) :=
  ∀ q, Width m q<h → (e=true ∨ q a=false) → Unseen m s (after p q)
def resilient (e : Bool) (m d h s a : Nat) (f : Album) :=
  sole m d a f ∧ ∀ i<d, persists e m h s a (Keep d f i)
def feasible (e : Bool) (m d h s b : Nat) :=
  ∃ a f, resilient e m d h s a f ∧ Limit m d b f

variable {m h s a d : Nat} {p q : Mask} {e : Bool}
theorem find (L : Width m q < h) (G : h ≤ Width m p) :
    ∃ j<m, p j=true ∧ q j=false := by
  apply Classical.byContradiction
  intro bad
  have T : Width m p ≤ Width m q := by
    apply le
    intro j J
    cases A : p j <;> cases B : q j <;> first | decide | exact (bad ⟨j,J,A,B⟩).elim
  omega

theorem persists_iff (A : a<m) (real : p a=true) :
    persists e m h s a p ↔ protect e m h s a p := by
  constructor
  · intro R
    have F : safe m h s a p := by
      intro i I
      apply Nat.le_of_not_gt
      intro small
      have f : rivals p s a i a=false := by simp [rivals,other]
      obtain ⟨j,k,⟨_,u⟩,⟨_,v⟩,ne⟩ := R (rivals p s a i) small (Or.inr f) i I
      simp [onBit,after,rivals,other] at u v
      unfold different at ne
      grind
    cases e
    · exact F
    · refine ⟨F,?_⟩
      intro i I
      apply Nat.le_of_not_gt
      intro small
      obtain ⟨j,k,⟨_,u⟩,⟨_,v⟩,ne⟩ := R (matchesAt p s a i) small (Or.inl rfl) i I
      simp [onBit,after,matchesAt,other] at u v
      unfold different at ne
      have bit (r : Nat) : Sale s r i<2 := Nat.mod_lt _ (by decide)
      have := bit j
      have := bit k
      have := bit a
      grind
  · intro H q L choose i I
    obtain ⟨j,J,X,Y⟩ := find L ((weak H) i I)
    have u : p j=true ∧ Sale s j i≠Sale s a i := by
      simpa [rivals,other] using X
    have first : Accept m (after p q) j := ⟨J,by simp [onBit,after,u.1,Y]⟩
    rcases choose with rfl|z
    · change strong m h s a p at H
      obtain ⟨k,K,V,W⟩ := find L (H.2 i I)
      have v : p k=true ∧ Sale s k i=Sale s a i := by
        simpa [matchesAt,other] using V
      exact ⟨j,k,first,⟨K,by simp [onBit,after,v.1,W]⟩,
        show Sale s j i ≠ Sale s k i by rw [v.2];exact u.2⟩
    · exact ⟨j,a,first,⟨A,by simp [onBit,after,real,z]⟩,u.2⟩

theorem counts (e : Bool) (m d h s a : Nat) (f : Album) :
    resilient e m d h s a f ↔ leaks e m d h s a f := by
  constructor
  · rintro ⟨x,y⟩
    exact ⟨x,fun i I => (persists_iff x.1 (remains x i)).mp (y i I)⟩
  · rintro ⟨x,y⟩
    exact ⟨x,fun i I => (persists_iff x.1 (remains x i)).mpr (y i I)⟩

theorem price (e : Bool) (m d h s b : Nat) (D : 0<d) (H : 0<h) :
    feasible e m d h s b ↔ 1+d*(2*h) ≤ m ∧ 1+d*(2*h) ≤ b+2*h := by
  unfold feasible
  simp only [counts]
  exact sharp e m d h s b D H

theorem ordinary (e : Bool) (m d s : Nat) (S : s<2) (f : Album) :
    (∃ a, resilient e m d 1 s a f) ↔ Breaks m d s f := by
  have keep (a : Nat) (p : Mask) : persists e m 1 s a p ↔ Unseen m s p := by
    constructor
    · intro T i I
      have cost : Width m (fun _ => false) < 1 := by
        change sum m (fun _ => 0) < 1
        rw [const]; omega
      obtain ⟨j,k,⟨J,X⟩,⟨K,Y⟩,D⟩ := T _ cost (Or.inr rfl) i I
      exact ⟨j,k,⟨J,by simpa [after,onBit] using X⟩,⟨K,by simpa [after,onBit] using Y⟩,D⟩
    · intro H q L _
      have empty (i : Nat) (I : i<m) : q i=false := by
        have eq : sum m (entries q) ≤ sum m (fun _ => 0) := by
          rw [const];change sum m (entries q)<1 at L;omega
        have z := tight (f:=fun _ => 0) (g:=entries q) (by intros;omega) eq i I
        unfold entries asN at z
        cases v : q i <;> simp [v] at z ⊢
      intro i I
      obtain ⟨j,k,⟨J,X⟩,⟨K,Y⟩,D⟩ := H i I
      exact ⟨j,k,⟨J,by simpa [after,onBit,empty j J] using X⟩,
        ⟨K,by simpa [after,onBit,empty k K] using Y⟩,D⟩
  constructor
  · rintro ⟨a,L,R⟩
    refine ⟨fun i I => (keep a _).mp (R i I),(known_law m s S _).mpr ?_⟩
    exact ⟨a,⟨L.1,(L.2 a L.1).mpr rfl⟩,fun j H => (L.2 _ H.1).mp H.2⟩
  · rintro ⟨openAll,unique⟩
    obtain ⟨a,⟨A,X⟩,Y⟩ := (known_law m s S _).mp unique
    refine ⟨a,⟨A,?_⟩,fun i I => (keep a _).mpr (openAll i I)⟩
    intro j J
    exact ⟨fun T => Y j ⟨J,T⟩,fun e => e.symm ▸ X⟩
end Clues
