import Embed
namespace Gaps
open Bell

/-- If the two end runs are one circular run, fold the last onto the
first and reverse the initial bit. -/
def fold (f : MapN) (r : Nat) (v : Card) : Card :=
  if f (v.k-1)=r then ⟨1-v.b,1⟩ else ⟨v.b,f (v.k-1)+1⟩
def onto (n : Nat) (p : Mask) (f : MapN) (r : Nat) (u v : Card) :=
  live n p v ∧ u=fold f r v

variable {n l b r i : Nat} {p : Mask} {a f : MapN}

theorem location {v : Card} (h : live n p v) : inPlay n p (v.k-1) := by
  exact ⟨by unfold live Legal at h;omega,h.2⟩

theorem bits {u v : Card} (e : onto n p f r u v) : u.b<2 ∧ v.b<2 := by
  obtain ⟨h,rfl⟩ := e
  unfold live Legal at h
  unfold fold
  split <;> dsimp only <;> omega

theorem timing (h : Runs n p l b a f) (q : l ≤ r+1) {v : Card} (e : live n p v) :
    f (v.k-1) ≤ r ∧ ∀ j < l, a j < v.k ↔ j ≤ f (v.k-1) := by
  obtain ⟨z,_,ord⟩ := h.2 _ (location e)
  have c := e.1.2.1
  refine ⟨by omega,fun j jl => ?_⟩
  have := ord j jl
  omega

theorem up_tests (h : Runs n p l b a f) (u : r ≤ l) (v : l ≤ r+1) (N : 0<n) :
    Tests r n (onto n p f r) := by
  intro i ir
  by_cases z : i=0
  · subst i
    by_cases seam : r<l
    · refine ⟨a r,(h.1 _ seam).1.1,mirror (fun _ _ => bits) (Or.inr ?_)⟩
      rintro _ c ⟨m,rfl⟩
      have t := (timing h v m).2 r seam
      have w := (timing h v m).1
      have g := m.1.1
      unfold phase fold
      split <;> dsimp only <;> split <;> split <;> omega
    · refine ⟨0,N,mirror (fun _ _ => bits) (Or.inl ?_)⟩
      rintro _ c ⟨m,rfl⟩
      have x := (h.2 _ (location m)).1
      have t := m.1.2.1
      unfold phase fold
      split <;> dsimp only <;> (repeat' split) <;> omega
  · have il : i<l := by omega
    refine ⟨a i,(h.1 i il).1.1,mirror (fun _ _ => bits) (Or.inl ?_)⟩
    rintro _ c ⟨m,rfl⟩
    have t := (timing h v m).2 i il
    have g := m.1.1
    unfold phase fold
    split <;> dsimp only <;> (repeat' split) <;> omega

theorem amount (h : Runs n p l b a f) (odd : r%2=1)
    {v : Card} (e : live n p v) :
    repair (fold f r v) = 2*((v.b+(v.k-1)+b)%2) := by
  obtain ⟨_,c,_⟩ := h.2 _ (location e)
  have z := e.1.1
  unfold fold
  split <;> simp only [repair] <;> omega

theorem up (h : Runs n p l b a f) (v : 0<l) (N : 0<n) :
    Carries (turns l) n (Legal (turns l)) (live n p) (onto n p f (turns l)) := by
  have ⟨s,z,w⟩ := odd v
  refine ⟨up_tests h z w N,?_,?_⟩
  · intro x hx
    refine ⟨_,?_,hx,rfl⟩
    have c := (timing h w hx).1
    have t := hx.1.1
    unfold Legal fold
    split <;> dsimp only <;> omega
  · rintro _ _ x y ⟨u,rfl⟩ ⟨m,rfl⟩ eq
    rw [amount h s u,amount h s m] at eq
    have l1 := u.1.2.1
    have l2 := m.1.2.1
    unfold repair
    omega

theorem costs (s : Size n p r) (liveP : ∃ i, inPlay n p i) (q : Nat) :
    (adaptive n (live n p) q ↔ 2*r ≤ 2^q) ∧
    (fixed n (live n p) q ↔ r ≤ q) := by
  obtain ⟨l,b,a,f,h,rfl⟩ := s
  obtain ⟨i,m⟩ := liveP
  have y := (h.2 _ m).1
  have z : 0<l := by omega
  have ⟨o,lt,_⟩ := odd z
  have u := up h z (Nat.lt_of_le_of_lt (Nat.zero_le i) m.1)
  have d := down h (by omega : 0 < turns l) lt
  rw [← Bell.adaptive_iff o,← full_fixed o]
  exact ⟨⟨move d,move u⟩,⟨list_move d,list_move u⟩⟩

theorem unique {s : Nat} (x : Size n p r) (y : Size n p s) (exist : ∃ i,inPlay n p i) : r=s := by
  have a := (costs x exist r).2.mpr (Nat.le_refl _)
  have b := (costs y exist s).2.mpr (Nat.le_refl _)
  exact Nat.le_antisymm ((costs x exist s).2.mp b) ((costs y exist r).2.mp a)
end Gaps
