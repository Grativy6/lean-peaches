import PrivateState

/- A controller has k private states. At time k there are k+1
   possible counts, so two necessarily agree. Their still-unpaid
   increments are equal term by term. -/
noncomputable section
namespace OnePlateau
open Online PrivateState

def realizable (n k : ℕ) (w F : Profile) :=
  possible n w F ∧ ∃ r : History → Fin k, consistent n F r

/-- Entries p through p+n-k are capped by the allowance for p.
    Positions are zero-based. The index n counts events, not bits. -/
def marginal (n k p : ℕ) (w : Profile) (j : ℕ) : ℝ :=
  if p ≤ j ∧ j ≤ p+(n-k) then allowance n w p else allowance n w j

def profile (n k p : ℕ) (w : Profile) : Profile
  | 0 => 0
  | j+1 => profile n k p w j + marginal n k p w j

theorem increment (n k p : ℕ) (w : Profile) (j : ℕ) :
    delta (profile n k p w) j = marginal n k p w j := by
  rw [delta,profile]; ring

theorem collision {n k : ℕ} {F : Profile} {r : History → Fin k}
    (p : consistent n F r) :
    ∃ a b : ℕ, a < b ∧ b ≤ k ∧
      ∀ t, k+t<n → delta F (a+t) = delta F (b+t) := by
  let read (i : Fin (k+1)) := r (prefixOf k i.val)
  have bad : ¬ Function.Injective read := by
    intro inj
    have u := Fintype.card_le_of_injective read inj
    simp at u
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨i,j,eq,ne⟩ := bad
  have l : (prefixOf k i.val).length = k := length_of (by omega)
  have u : (prefixOf k j.val).length = k := length_of (by omega)
  have c (t : ℕ) (h : k+t<n) : delta F (i.val+t) = delta F (j.val+t) := by
    have q := future p t _ _ (l.trans u.symm) eq (by omega)
    rwa [hits_of,hits_of] at q
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun a => ne (Fin.ext a)) with a|b
  · exact ⟨i.val,j.val,a,by omega,c⟩
  · exact ⟨j.val,i.val,b,by omega,fun t h => (c t h).symm⟩

/-- Repeatedly go back by the collision distance until the index is
    strictly less than b. This also covers nonmonotone output laws. -/
theorem repeated {n k a b : ℕ} {F : Profile} (ab : a < b) (_bound : b ≤ k)
    (same : ∀ t, k+t<n → delta F (a+t) = delta F (b+t))
    (j : ℕ) (hi : j < b+(n-k)) :
    ∃ s : ℕ, s < b ∧ delta F j = delta F s := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases lt : j<b
    · exact ⟨j,lt,rfl⟩
    have jump := same (j-b) (by omega)
    rw [show b+(j-b)=j by omega] at jump
    obtain ⟨s,lo,p⟩ := ih (a+(j-b)) (by omega) (by omega)
    exact ⟨s,lo,jump.symm.trans p⟩

theorem comparison {n k : ℕ} {w F : Profile} (kn : k ≤ n)
    (ok : realizable n k w F) :
    ∃ p, p < k ∧ ∀ j, j < n → delta F j ≤ marginal n k p w j := by
  obtain ⟨p,⟨r,h⟩⟩ := ok
  obtain ⟨a,b,ab,bk,e⟩ := collision h
  have prices := ((local_iff n w F).mp p).2
  refine ⟨b-1,by omega,fun j lj => ?_⟩
  unfold marginal
  split
  · obtain ⟨s,l,eq⟩ := repeated ab bk e j (by omega)
    exact eq.trans_le ((prices s (by omega)).2.trans
      (nondecreasing w (by omega) (by omega)))
  · exact (prices j lj).2

theorem dominates {n k : ℕ} {w F : Profile} (kn : k ≤ n)
    (ok : realizable n k w F) :
    ∃ p, p < k ∧ ∀ j, j ≤ n → F j ≤ profile n k p w j := by
  obtain ⟨p,pk,h⟩ := comparison kn ok
  refine ⟨p,pk,?_⟩
  intro j
  induction j with
  | zero => exact fun _ => ((local_iff _ _ _).mp ok.1).1.le
  | succ j ih =>
    intro l
    have u := h j l
    unfold delta at u
    rw [profile]
    linarith [ih (by omega)]

end OnePlateau
