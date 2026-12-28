import MissingSeats

namespace Paid
open MissingSeats Window.Shorter Window.K Window.Warning Window.Roots Finset

theorem local_data (k : ℕ) (p : 16≤k) (q : k≤64) : supply k :=
  Ticket.small_inputs p q

theorem rows (k : ℕ) (p : 16≤k) (q : k≤64) :
    2*k+1∈exactRows k ∧ (exactRows k).Finite ∧ (exactRows k).ncard≤ceiling k :=
  rows_law k p q (local_data k p q)

theorem joint (k : ℕ) (p : 16≤k) (q : k≤64) (e : k%2=0)
    (s f : Finset ℕ) (yes : ∀ n∈s, Extra n k) (no : ∀ n∈f, Ticket.miss k n) :
    s.card+f.card≤ceiling k :=
  pair_law k p q e (local_data k p q) s f (fun n h => ⟨trivial,yes n h⟩) no

theorem forty_six (f : Finset ℕ) (no : ∀ n∈f, Ticket.miss 46 n) :
    (exactRows 46).ncard+f.card≤45 := by
  have fin := (rows 46 (by decide) (by decide)).2.1
  rw [Set.ncard_eq_toFinset_card _ fin]
  have equal : ceiling 46=45 := short_law.2.1
  rw [←equal]
  exact joint 46 (by decide) (by decide) (by decide) _ f
    (fun n m => (included _ _).mp (fin.mem_toFinset.mp m)) no

theorem inputs (t : ℕ) : lines (Ticket.prog t) (Ticket.prog t-4) :=
  Ticket.stripe_inputs t

theorem formerly (t : ℕ) : prior (Ticket.prog t) 4 :=
  original_law t _ rfl (inputs t)

theorem sooner (t : ℕ) :
    together (Ticket.prog t) (Ticket.prog t-4) :=
  stripe_law t _ rfl (inputs t)

theorem combined (t : ℕ) :
    let k := Ticket.prog t
    ∀ s f : Finset ℕ, (∀ n∈s, start k≤n.log2 ∧ Extra n k) →
      (∀ n∈f, start k≤n.log2 ∧ 2^((27*(k*n.log2)+31)/32) ∣ ways n k ∧ ¬Extra n k) →
        s.card+f.card+4≤k := by
  intro k s f hits misses
  have large : 33554432≤k := (Ticket.prog_facts t).1
  have price : Ticket.grade k=27 := grade_law t k rfl
  have no (n : ℕ) (mem : n∈f) : Ticket.miss k n := by
    obtain ⟨beginning,dv,apart⟩ := misses n mem
    refine ⟨Ticket.from_offer (by omega) beginning ?_,apart⟩
    rw [price]
    exact dv
  have h : s.card+f.card≤k-4 := sooner t s f hits no
  omega

theorem complete_if (t : ℕ) (h : Ticket.earlier (Ticket.prog t)) :
    whole (Ticket.prog t) (Ticket.prog t-4+1) :=
  early_law t _ rfl (inputs t) h

end Paid
