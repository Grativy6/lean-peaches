import PrefixRead

namespace Slips

variable {p q r i j t : Nat} {f : Word}

theorem full (B : small p p f) (I : ∀ i j,i<p → j<p → f i=f j → i=j) {y} (Y : y<p) :
    ∃ i,i<p ∧ f i=y := by
  classical
  apply Classical.byContradiction
  intro M
  have N (x) (X : x<p) (E : f x=y) : False := M ⟨x,X,E⟩
  have D : p+1≤p := by
    apply fit (f:=fun i => if i<p then f i else y)
    · intro i _
      dsimp only
      split
      · exact B i (by omega)
      exact Y
    · intro i j X Z
      split <;> split <;> intro E
      · exact I _ _ (by omega) (by omega) E
      · exact (N i (by omega) E).elim
      · exact (N j (by omega) E.symm).elim
      · omega
  omega

theorem inside (I : i<p) (T : t<q) : i*q+t<p*q := by
  have A := Nat.mul_le_mul_right q I
  rw [Nat.succ_mul] at A
  omega

theorem step (L : i<j) (q : Nat) : i*q+q≤j*q := by
  rw [←Nat.succ_mul]
  exact Nat.mul_le_mul_right q L

theorem phase (A : early (p*q) q f) (T : t<q) (I : i<p) (J : j<p)
    (E : f (i*q+t)=f (j*q+t)) : i=j := by
  have S := (early_iff _ _ _).mp A
  rcases Nat.lt_trichotomy i j with L|L|L
  · have B := step L q
    have := S _ _ (inside I T) (inside J T) (by omega) E
    omega
  · exact L
  · have B := step L q
    have := S _ _ (inside J T) (inside I T) (by omega) E.symm
    omega

theorem rigid (B : small (p*q) p f) (A : early (p*q) q f)
    (T : t<q) (I : i<p) : f (i*q+t)=f (i*q) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have M : small p p (fun j => f (j*q+t)) := fun _ J => B _ (inside J T)
    have Y : i*q<p*q := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (inside I T)
    obtain ⟨j,J,E⟩ := full M (fun _ _ U V => phase A T U V) (B _ Y)
    change f (j*q+t)=f (i*q) at E
    rcases Nat.lt_trichotomy i j with L|L|L
    · have Z := step L q
      have S := (early_iff _ _ _).mp A _ _ Y (inside J T) (by omega) E.symm
      omega
    · exact L.symm ▸ E
    · rw [ih j L J] at E
      have V := phase A (t:=0) (by omega) J I (by simpa using E)
      omega

def same_slot (p q : Nat) (f : Word) :=
  ∀ i j,i<p*q → j<p*q → (f i=f j ↔ i/q=j/q)

theorem forced (Q : 0<q) (P : small (p*q) p f) (A : early (p*q) q f) : same_slot p q f := by
  have D (x : Nat) (X : x<p*q) : x/q<p := (Nat.div_lt_iff_lt_mul Q).mpr X
  have E (x : Nat) (X : x<p*q) : f x=f (x/q*q) := by
    have R := rigid P A (Nat.mod_lt x Q) (D x X)
    rw [Nat.add_comm,Nat.mul_comm (x/q),Nat.mod_add_div] at R
    rwa [Nat.mul_comm (x/q)]
  intro i j I J
  rw [E i I,E j J]
  constructor
  · intro H
    exact phase A (t:=0) Q (D i I) (D j J) (by simpa using H)
  · intro H;rw [H]

end Slips
