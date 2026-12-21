import Pascal

/- One bit can suppress the pair of each specified mixed past
   exactly at powers of two, with the first new gap held fixed. -/
noncomputable section
namespace Dyadic
open GapWord Pattern Flow Hidden Earned Packets Masks TruePair
variable {w : Rates} {N D : ℕ}

def protectedPair (w : Rates) (N D : ℕ) (p : Word) :=
  ∀ μ, keeps μ w N D → tagged μ N D → history μ p 3

theorem diagonal (f : ℕ) : ways f f=1 := by cases f <;> simp [ways]

theorem witness (f : ℕ) (l : f≤N) :
    ∃ p : Word, p.length=N ∧ GapWord.last p=f ∧ changes p=f := by
  obtain ⟨p,g⟩ := Finset.card_eq_one.mp ((number N f f l).trans (diagonal f))
  exact ⟨p,(member _ _ _ _).mp (by rw [g];exact Finset.mem_singleton_self _)⟩

/-- At least one protected past of a prescribed count exists
    exactly when that count occurs an odd number of times. -/
theorem level (a : optimal w 0 N D) (f : ℕ) (l : f≤N) :
    (∃ p : Word, p.length=N ∧ changes p=f ∧ protectedPair w N D p) ↔ Odd (N.choose f) := by
  constructor
  · rintro ⟨p,h,rfl,u⟩
    exact ((Bit.survives a h).mp u).2
  intro odd
  obtain ⟨p,h,i,j⟩ := witness _ l
  refine ⟨p,h,j,(Bit.survives a h).mpr ?_⟩
  rw [i,j,diagonal]
  exact ⟨by decide,odd⟩

theorem sharp (a : optimal w 0 N D) (pos : 0<N) :
    (∀ p : Word, p.length=N → (protectedPair w N D p ↔ changes p=0 ∨ changes p=N)) ↔
      ∃ k : ℕ, N=2^k := by
  rw [← Pascal.boundary pos]
  constructor
  · intro all f l r
    by_contra odd
    obtain ⟨p,len,i,j⟩ := (level a f r.le).mpr (Nat.not_even_iff_odd.mp odd)
    have := (all p len).mp j
    omega
  intro mid p l
  constructor
  · intro h
    have odd := ((Bit.survives a l).mp h).2
    have le := (count_le p).trans ((in_range p).trans_eq l)
    by_contra! e
    exact Nat.not_even_iff_odd.mpr odd (mid _ (by omega) (by omega))
  intro h μ k _
  have u := (Ends.extreme p).mpr (by rwa [l])
  exact TruePair.required (w:=w) (D:=D) (by rwa [l]) k.shown u

theorem previous (a : optimal w 0 N D) :
    (∀ f, f≤N → ∃ p : Word, p.length=N ∧ changes p=f ∧ protectedPair w N D p) ↔
      ∃ k : ℕ, N+1=2^k := by
  rw [← Pascal.boundary (Nat.succ_pos N),← Pascal.previous]
  exact forall_congr' fun f => forall_congr' fun l => level a f l

end Dyadic
