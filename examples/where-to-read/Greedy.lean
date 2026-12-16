import Visible

/-! The first uncovered start advances by one past the right endpoint
of its own allowed interval. Exactly that many addresses are necessary. -/
namespace PrimeWorkshop.Column
open Handle

def front : ℕ → ℕ
  | 0 => 1
  | j+1 => limit (front j) + 1

theorem front_pos (j : ℕ) : 0 < front j := by cases j <;> simp [front]

theorem grows : StrictMono front := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [front]
  exact Nat.lt_succ_of_le (span (front_pos j))

variable {b N : ℕ}

/-- The starts at the greedy boundaries have pairwise disjoint allowed
intervals. They force different signals in every successful scheme. -/
theorem cannot_skip (ok : visible N b) : N < front b := by
  by_contra! le
  obtain ⟨sendTo,dec,L,small,h⟩ := ok
  have works (j : ℕ) (hj : j ≤ b) :
      sendTo (front j) ∈ L ∧ allowed (front j) (sendTo (front j)) := by
    have cap := (grows.monotone hj).trans le
    have pos := front_pos j
    have m := (h (tight _ pos) ((tight_ask pos).le.trans cap) (tight_clear pos)).1
    rw [tight_ask] at m
    refine ⟨m,required (dec:=dec) pos ?_⟩
    intro x eq pre
    rw [←eq]
    exact (h x (eq.le.trans cap) pre).2
  have diff (j k : ℕ) (lt : j < k) (hk : k ≤ b) :
      sendTo (front j) < sendTo (front k) := by
    have step := grows.monotone (show j+1 ≤ k from lt)
    rw [front] at step
    exact Nat.lt_of_succ_le ((Nat.succ_le_succ (works j (lt.le.trans hk)).2.2).trans
      (step.trans (works k hk).2.1))
  have need : (Finset.range (b+1)).card ≤ L.card := by
    refine Finset.card_le_card_of_injOn (fun j => sendTo (front j)) (fun j hj =>
      (works j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).1) ?_
    intro j hj k hk e
    rcases lt_trichotomy j k with lt|eq|gt
    · exact ((diff _ _ lt (Nat.le_of_lt_succ (Finset.mem_range.mp hk))).ne e).elim
    · exact eq
    exact ((diff _ _ gt (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).ne e.symm).elim
  rw [Finset.card_range] at need
  omega

/-- Construct both functions. On the new block the same position is
sent for every start. The reader can tell which block issued that position. -/
theorem construct (b : ℕ) :
    ∃ (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ) (L : Finset ℕ), L.card ≤ b ∧
      ∀ x : Case, ask x < front b → clear x →
        f (ask x) ∈ L ∧ f (ask x) < front b ∧ good g x (f (ask x)) := by
  induction b with
  | zero =>
    refine ⟨id,fun _ _ => 0,∅,by simp,?_⟩
    intro x lt _
    have := (query_first x).1.1
    rw [front] at lt
    omega
  | succ b ih =>
    obtain ⟨f,g,L,small,h⟩ := ih
    let t := limit (front b)
    have start : front b ≤ t := span (front_pos b)
    refine ⟨fun s => if s < front b then f s else t,
      fun j => if j = t then interpret (front b) j else g j,
      insert t L,(Finset.card_insert_le ..).trans (Nat.succ_le_succ small),?_⟩
    intro x hi pre
    change ask x < t+1 at hi
    rw [show front (b+1) = t+1 from rfl]
    by_cases lt : ask x < front b
    · obtain ⟨mem,prior,yes⟩ := h x lt pre
      have ne := (prior.trans_le start).ne
      refine ⟨by simp [lt,mem],?_,?_⟩
      · simpa only [ite_eq_left lt] using (prior.trans_le start).trans (Nat.lt_succ_self _)
      simpa [good,lt,ne] using yes
    have yes := serve (x:=x) (s:=front b) (not_lt.mp lt) (Nat.le_of_lt_succ hi)
      (le_refl t) pre
    simp [lt,good] at yes ⊢
    exact yes

theorem visible_price : visible N b ↔ N < front b := by
  refine ⟨cannot_skip,fun lt => ?_⟩
  obtain ⟨f,g,L,small,h⟩ := construct b
  refine ⟨f,g,L,small,?_⟩
  intro x le pre
  obtain ⟨mem,_,yes⟩ := h x (le.trans_lt lt) pre
  exact ⟨mem,yes⟩

#print axioms visible_price
end PrimeWorkshop.Column
