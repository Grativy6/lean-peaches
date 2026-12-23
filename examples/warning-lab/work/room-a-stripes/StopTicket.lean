import StoppingWidth
import CostShortcut

noncomputable section
namespace Stripes.BorrowTime
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling Lifted Reflection

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

variable {E F : ℕ}

/-- A short representative is enough to certify the *first*
    acceptable width for every actual word on the same parity. -/
structure Ticket (A k E : ℕ) : Prop where
  old : 19 < E
  fit : A ≤ k
  low : k < 2^E
  prev : k%2^(E-1) < A
  paid : High (moment A k 1) ((E:ℤ)-2)

theorem Ticket.to_stop (t : Ticket A k E) : Stops A k E := by
  refine ⟨t.old.le,by rw [Nat.mod_eq_of_lt t.low];exact t.fit,?_⟩
  intro i lo hi
  exact (residue_grows k (by omega : i ≤ E-1)).trans_lt t.prev

theorem Ticket.gives (t : Ticket A k E) (c : Choice A b β x C D W)
    (parity : k%2=x%2) : Stops A x E ∧ x%2^E=k := by
  have min := t.old
  have prices := c.prices
  have early : E ≤ W := by
    by_contra! more
    have eq := (c.data.dom.precision parity (by omega : 1 ≤ W)).mp
      ((c.high.sub (t.paid.of_le (by omega))).of_le (by omega))
    have prior := t.to_stop.first W (by omega) more
    rw [eq] at prior
    exact prior.not_ge c.full
  have same := (c.data.dom.precision parity (by omega : 1 ≤ E)).mp
    (((c.high.of_le (by omega)).sub t.paid).of_le (by omega))
  exact ⟨t.to_stop.copy same,same.symm.trans (Nat.mod_eq_of_lt t.low)⟩

theorem Ticket.from_check (test : ticket A k E m u)
    (past : 19 < E) (prev : k%2^(E-1) < A) : Ticket A k E :=
  ⟨past,test.1,test.2.1,prev,ticket_high test⟩

/-- A matching truncated word with too small a representative
    obstructs termination by e, without testing any higher bit. -/
theorem delayed (c : Choice A b β x C D W) (s : Stops A x E) (lo : 19 ≤ e) :
    e < E ↔ ∃ k < A, k < 2^e ∧ k%2=x%2 ∧ High (moment A k 1) ((e:ℤ)-2) := by
  have endBound := s.before_end c
  have lower := s.minimum
  constructor
  · intro late
    have same := Nat.mod_mod x (2^e)
    have parity := parity_of_mod (by omega : 1 ≤ e) same
    refine ⟨_,s.first e lo late,Nat.mod_lt _ (Nat.two_pow_pos _),parity,?_⟩
    have change := (c.data.dom.precision parity (by omega : 1 ≤ e)).mpr same
    have high := (c.high.of_le (by omega : (e:ℤ)-2 ≤ W-2)).sub (change.of_le (by omega))
    simpa using high
  rintro ⟨k,small,_,parity,hit⟩
  by_contra! old
  have same := (c.data.dom.precision parity (by omega : 1 ≤ E)).mp
    (((c.high.of_le (by omega)).sub (hit.of_le (by omega : (E:ℤ)-2 ≤ (e:ℤ)-2))).of_le
      (by omega))
  have top := s.hit
  rw [← same] at top
  exact small.not_ge (top.trans (Nat.mod_le _ _))

end Stripes.BorrowTime
