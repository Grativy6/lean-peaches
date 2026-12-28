import Receipts
namespace Repair
def partner (n : Nat) (s : Stock) :=
  ∀ i<n, ∀ x, s i x=true → ∃ j<n, i≠j ∧ s j (!x)=true

def detour (i j : Nat) (x : Bool) : Bits :=
  fun k => if i<k ∧ k≤j then !x else x

variable {n i j : Nat} {s : Stock} {x : Bool}
theorem two_steps (l : i<j) (r : j<n) (a : s i x=true) (b : s j (!x)=true) :
    Walk n false s (detour i j x) ∧
    detour i j x i=x ∧ detour i j x (i+1)=(!x) ∧
    detour i j x j=(!x) ∧ detour i j x (j+1)=x := by
  have i1 : i<i+1 ∧ i+1≤j := by omega
  have n1 : ¬ (i<n ∧ n≤j) := by omega
  refine ⟨⟨by simp [detour,n1],?_⟩,by simp [detour],by simp [detour,i1.2],
    by simp [detour,l],by simp [detour,show ¬j+1≤j by omega]⟩
  intro k _
  by_cases e : k=i
  · subst k;exact Or.inr (by simpa [detour] using a)
  by_cases d : k=j
  · subst k;exact Or.inr (by simpa [detour,l] using b)
  left;unfold detour
  split <;> split <;> first | rfl | omega

theorem even_iff (n : Nat) (s : Stock) : full n false s ↔ partner n s := by
  constructor
  · intro H i I x A
    obtain ⟨w,⟨eq,T⟩,U,V⟩ := H i I x (!x) (Or.inr A)
    have E : w n = w 0 := by simpa using eq
    by_cases e : w 0=x
    · have ne : w (i+1) ≠ w n := by rw [E,e,V];cases x <;> decide
      obtain ⟨j,l,r,B⟩ := exit_at T I (Nat.le_refl n) ne
      exact ⟨j,r,by omega,by rwa [V] at B⟩
    · have P : w 0=(!x) := by cases x <;> cases c : w 0 <;> simp_all
      obtain ⟨j,l,r,B⟩ := exit_at T (Nat.zero_le i) (Nat.le_of_lt I) (by rwa [U])
      exact ⟨j,by omega,by omega,by rwa [P] at B⟩
  · intro H i I x y A
    by_cases e : y=x
    · exact ⟨fun _ => x,⟨by simp,fun _ _ => Or.inl rfl⟩,rfl,e.symm⟩
    have E : y=(!x) := by cases x <;> cases y <;> simp_all
    subst y
    have a := A.resolve_left e
    obtain ⟨j,J,D,b⟩ := H i I x a
    by_cases L : i<j
    · obtain ⟨W,P,Q,_⟩ := two_steps L J a b
      exact ⟨_,W,P,Q⟩
    · obtain ⟨W,_,_,P,Q⟩ := two_steps (by omega : j<i) I b (by simpa using a)
      exact ⟨_,W,by simpa using P,Q⟩

theorem preserved (n : Nat) (g : Bits) (s : Stock) (E : prefixBit g n=false) :
    witnessed n g s ↔ partner n (labels g s) := by
  rw [witness_iff,recode,E,even_iff]

theorem no_cost (n : Nat) (g : Bits) (s : Stock) (k : Nat) (E : prefixBit g n=false) :
    repairable n g s k := by
  refine ⟨sealed,fun i _ x e => Bool.noConfusion e,
    ⟨[],Nat.zero_le _,fun i _ x e => Bool.noConfusion e⟩,?_⟩
  rw [recode,E,even_iff]
  exact fun _ _ _ e => Bool.noConfusion e
end Repair
