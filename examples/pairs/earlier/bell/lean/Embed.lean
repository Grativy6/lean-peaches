import Transport
namespace Gaps
open Bell

def phase (u : Card) (i : Nat) := if i<u.k then u.b else 1-u.b
def Echo (R : Link) (i j : Nat) :=
  (∀ u v, R u v → (qty u i=1 ↔ qty v j=1)) ∨
  (∀ u v, R u v → (qty u i=1 ↔ qty v j≠1))

theorem answer {u : Card} (l : u.b<2) (i : Nat) : qty u i=1 ↔ phase u i%2≠i%2 := by
  unfold qty phase
  split <;> omega

theorem mirror {i j : Nat} {R : Link} (bits : ∀ u v, R u v → u.b<2 ∧ v.b<2)
    (key : (∀ u v, R u v → phase u i=phase v j) ∨
      (∀ u v, R u v → phase u i+phase v j=1)) : Echo R i j := by
  rcases key with key|key <;> by_cases e : i%2=j%2
  · left;intro u v z
    have h := bits u v z
    rw [answer h.1,answer h.2,key u v z,e]
  · right;intro u v z
    have h := bits u v z
    rw [ne_eq,answer h.2,answer h.1,key u v z]
    omega
  · right;intro u v z
    have h := bits u v z
    have := key u v z
    rw [ne_eq,answer h.2,answer h.1]
    omega
  · left;intro u v z
    have h := bits u v z
    have := key u v z
    rw [answer h.1,answer h.2]
    omega

variable {n l b r : Nat} {p : Mask} {a f : MapN}

/-- Count how many chosen representatives precede a physical book. -/
theorem split_at (h : Runs n p l b a f) (i r : Nat) (z : r≤l) :
    ∃ t ≤ r, ∀ j < r, a j < i ↔ j<t := by
  induction r with
  | zero => exact ⟨0,by omega,by omega⟩
  | succ r ih =>
    by_cases e : a r < i
    · refine ⟨r+1,Nat.le_refl _,?_⟩
      intro j l'
      have := sorted h (Nat.lt_of_lt_of_le l' z) z
      omega
    obtain ⟨t,v,w⟩ := ih (by omega)
    refine ⟨t,by omega,?_⟩
    intro j u
    by_cases d : j=r
    · subst j;omega
    exact w j (by omega)

def embed (a : MapN) (r : Nat) (u v : Card) :=
  Legal r v ∧ u.b=v.b ∧ u.k=a (v.k-1)+1

theorem down_tests (h : Runs n p l b a f) (pos : 0<r) (z : r≤l) :
    Tests n r (embed a r) := by
  intro i _
  obtain ⟨t,bound,g⟩ := split_at h i r z
  have bits : ∀ u v, embed a r u v → u.b<2 ∧ v.b<2 := by
    intro u v e
    unfold embed Legal at e
    omega
  by_cases e : t<r
  · refine ⟨t,e,mirror bits (Or.inl ?_)⟩
    rintro u v ⟨hv,d,c⟩
    unfold Legal at hv
    have := g (v.k-1) (by omega)
    unfold phase
    split <;> split <;> omega
  · refine ⟨0,pos,mirror bits (Or.inr ?_)⟩
    rintro u v ⟨hv,d,c⟩
    unfold Legal at hv
    have := g (v.k-1) (by omega)
    unfold phase
    split <;> split <;> omega

theorem down (h : Runs n p l b a f) (pos : 0<r) (z : r≤l) :
    Carries n r (live n p) (Legal r) (embed a r) := by
  refine ⟨down_tests h pos z,?_,?_⟩
  · intro v hv
    have m := (h.1 (v.k-1) (by unfold Legal at hv;omega)).1
    have y := m.1
    exact ⟨⟨v.b,a (v.k-1)+1⟩,⟨⟨hv.1,by simp;omega⟩,by simpa using m.2⟩,hv,rfl,rfl⟩
  · rintro u v x y ⟨hx,lx,rx⟩ ⟨hy,ly,ry⟩ same
    unfold Legal at hx hy
    have := color h (show x.k-1<l by omega)
    have := color h (show y.k-1<l by omega)
    unfold repair at *
    omega
end Gaps
