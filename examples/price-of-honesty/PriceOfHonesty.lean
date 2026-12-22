import Std

/-!
# The Price of Honesty
Workshop 40 · Christopher D. Pang with Hearthline · Lean PEACHES

Fix the facts after a disclosure and its initial response. A directed edge
records a possible next step and its nonnegative integer cost. At unit
scale, 1 means another interruption on already addressed grounds, 0 a
free step. Which steps deserve that label is an input to the model.

Theorems concern possible finite runs. No fairness or frequency is assumed.
The start matters. Only reachable states and transitions need bounds.
-/

namespace PriceOfHonesty

abbrev Edges (α : Type) := α → Nat → α → Prop

variable {α : Type} {E : Edges α} {s x y z : α} {c d w B : Nat}

/-- A finite run with exact cumulative cost, including the empty run. -/
inductive Run (E : Edges α) : α → α → Nat → Prop where
  | stop (x) : Run E x x 0
  | step {x y z w c} : E x w y → Run E y z c → Run E x z (w+c)

theorem single (e : E x w y) : Run E x y w :=
  Run.step e (.stop y)

theorem Run.append (p : Run E x y c) (q : Run E y z d) : Run E x z (c+d) := by
  induction p with
  | stop => simpa using q
  | step e _ ih => rw [Nat.add_assoc]; exact .step e (ih q)

def Reach (E : Edges α) (s x : α) := ∃ c, Run E s x c

theorem here : Reach E x x := ⟨0, .stop x⟩
theorem Reach.trans (p : Reach E x y) (q : Reach E y z) : Reach E x z := by
  obtain ⟨_, p⟩ := p
  obtain ⟨_, q⟩ := q
  exact ⟨_, p.append q⟩

theorem Reach.next (p : Reach E s x) (e : E x w y) : Reach E s y :=
  p.trans ⟨w, single e⟩

def BoundedBy (E : Edges α) (s : α) (B : Nat) :=
  ∀ ⦃y c⦄, Run E s y c → c ≤ B

def Unbounded (E : Edges α) (s : α) :=
  ∀ B : Nat, ∃ y c, Run E s y c ∧ B < c

def Covers (E : Edges α) (s : α) (states : List α) :=
  ∀ ⦃x⦄, Reach E s x → x ∈ states

def Cap (E : Edges α) (s : α) (W : Nat) :=
  ∀ ⦃x w y⦄, Reach E s x → E x w y → w ≤ W

/-- A charged edge and any way back. The return may be empty. -/
def PaidReturn (E : Edges α) (s : α) :=
  ∃ x y w, Reach E s x ∧ E x w y ∧ 0 < w ∧ Reach E y x

/-- Vertices of a route, including both ends. -/
inductive Route (E : Edges α) : α → α → List α → Prop where
  | stop (x) : Route E x x [x]
  | step {x y z w vs} : E x w y → Route E y z vs → Route E x z (x::vs)

/-- Mark one positive edge of a reachable simple directed cycle.
The route after that edge visits each vertex just once, including both
endpoints of the edge. A self-loop has the singleton return route. -/
def PositiveCycle (E : Edges α) (s : α) :=
  ∃ x y w vs, Reach E s x ∧ E x w y ∧ 0 < w ∧ Route E y x vs ∧ vs.Nodup

theorem Route.reach {vs} (p : Route E x y vs) : Reach E x y := by
  induction p with
  | stop => exact here
  | step e _ ih => exact Reach.trans ⟨_, single e⟩ ih

private theorem suffix {vs} (p : Route E x y vs) (nd : vs.Nodup) (mem : z ∈ vs) :
    ∃ zs, Route E z y zs ∧ zs.Nodup := by
  induction p with
  | stop x =>
    have e : z = x := List.mem_singleton.mp mem
    exact e.symm ▸ ⟨[x], .stop x, by simp⟩
  | @step x y u w vs edge rest ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · subst z
      exact ⟨_, .step edge rest, nd⟩
    · exact ih (List.nodup_cons.mp nd).2 tail

/-- Erase detours from any return path, keeping the charged edge separate. -/
theorem Reach.simple (p : Reach E x y) : ∃ vs, Route E x y vs ∧ vs.Nodup := by
  obtain ⟨_, p⟩ := p
  induction p with
  | stop x => exact ⟨[x], .stop x, by simp⟩
  | @step x y z w c edge _ ih =>
    obtain ⟨vs, path, nd⟩ := ih
    by_cases h : x ∈ vs
    · exact suffix path nd h
    · exact ⟨_, .step edge path, List.nodup_cons.mpr ⟨h, nd⟩⟩

theorem paidReturn_iff_cycle : PaidReturn E s ↔ PositiveCycle E s := by
  constructor
  · rintro ⟨x, y, w, rx, e, pos, back⟩
    obtain ⟨vs, path, nd⟩ := back.simple
    exact ⟨x, y, w, vs, rx, e, pos, path, nd⟩
  · rintro ⟨x, y, w, vs, rx, e, pos, path, _⟩
    exact ⟨x, y, w, rx, e, pos, path.reach⟩

theorem Run.laps (p : Run E x x c) (k : Nat) : Run E x x (k*c) := by
  induction k with
  | zero => simpa using Run.stop (E := E) x
  | succ k ih => rw [Nat.succ_mul]; exact ih.append p

/-- A single reachable cycle supplies a run beating each proposed budget. -/
theorem unbounded_of_return (h : PaidReturn E s) : Unbounded E s := by
  obtain ⟨x, y, w, ⟨a, enter⟩, e, pos, b, back⟩ := h
  have loop : Run E x x (w+b) := .step e back
  intro B
  have := Nat.le_mul_of_pos_right (B+1) (show 0 < w+b by omega)
  exact ⟨x, _, enter.append (loop.laps (B+1)), by omega⟩

variable {W : Nat} {states : List α}

/-- After a paid step with no possible return, discard its source from
the cover. Free steps may keep every state available. -/
theorem bound_of_no_return (cov : Covers E s states) (cap : Cap E s W)
    (safe : ¬PaidReturn E s) : BoundedBy E s ((states.length - 1)*W) := by
  classical
  intro y c path
  induction path generalizing states with
  | stop => exact Nat.zero_le _
  | @step x u y w c e rest ih =>
    have f : Reach E x u := ⟨_, single e⟩
    have nextCap : Cap E u W := fun _ _ _ r => cap (f.trans r)
    have nextSafe : ¬PaidReturn E u := by
      rintro ⟨a, b, p, ra, step, hp, ret⟩
      exact safe ⟨a, b, p, f.trans ra, step, hp, ret⟩
    by_cases zero : w = 0
    · rw [zero, Nat.zero_add]
      exact ih (fun _ r => cov (f.trans r)) nextCap nextSafe
    · have less : Covers E u (states.erase x) := by
        intro v r
        have ne : v ≠ x := by
          rintro rfl
          exact safe ⟨_, _, w, here, e, Nat.pos_of_ne_zero zero, r⟩
        exact (List.mem_erase_of_ne ne).mpr (cov (f.trans r))
      have room := ih less nextCap nextSafe
      have nonempty := List.length_pos_of_mem (less here)
      have reduce : states.length - 1 = ((states.erase x).length - 1) + 1 := by
        rw [List.length_erase_of_mem (cov here)] at nonempty ⊢
        omega
      rw [reduce, Nat.succ_mul]
      have := cap here e
      omega

/-- The converse uses both finiteness of the reachable states and a cap
on individual charges. The forward pumping argument needs neither. -/
theorem price_of_honesty (cov : Covers E s states) (cap : Cap E s W) :
    Unbounded E s ↔ PositiveCycle E s := by
  rw [← paidReturn_iff_cycle]
  refine ⟨fun h => Classical.byContradiction fun no => ?_, unbounded_of_return⟩
  obtain ⟨_, _, p, high⟩ := h ((states.length - 1)*W)
  exact Nat.not_lt_of_ge (bound_of_no_return cov cap no p) high

theorem unit_threshold (cov : Covers E s states) (cap : Cap E s 1) :
    Unbounded E s ↔ ∃ y c, Run E s y c ∧ states.length ≤ c := by
  have pos := List.length_pos_of_mem (cov here)
  constructor
  · intro h
    obtain ⟨y, c, p, gt⟩ := h (states.length-1)
    exact ⟨y, c, p, by omega⟩
  · rintro ⟨y, c, p, ge⟩
    apply (price_of_honesty cov cap).mpr
    apply paidReturn_iff_cycle.mp
    apply Classical.byContradiction
    intro no
    have := bound_of_no_return cov cap no p
    omega

/-! ## A local test for any proposed budget -/

/-- A reachable transition can spend credit, never replenish it.
Unreachable states have no obligations. -/
def Credit (E : Edges α) (s : α) (r : α → Nat) :=
  ∀ ⦃x w y⦄, Reach E s x → E x w y → w + r y ≤ r x

theorem Credit.along {r : α → Nat} (h : Credit E s r) (rx : Reach E s x)
    (p : Run E x y c) : c + r y ≤ r x := by
  induction p with
  | stop => simp
  | step e _ ih =>
    have := h rx e
    have := ih (rx.next e)
    omega

theorem Credit.bounds {r : α → Nat} (h : Credit E s r) (hB : r s ≤ B) :
    BoundedBy E s B := by
  intro y c p
  have := h.along here p
  omega

private theorem has_max {P : Nat → Prop} (zero : P 0) (bd : ∀ n, P n → n ≤ B) :
    ∃ m, P m ∧ ∀ n, P n → n ≤ m := by
  induction B with
  | zero => exact ⟨0, zero, bd⟩
  | succ k ih =>
    by_cases yes : P (k+1)
    · exact ⟨_, yes, bd⟩
    · apply ih
      intro n pn
      have ne : n ≠ k+1 := fun e => yes (e ▸ pn)
      have := bd n pn
      omega

def Exact (E : Edges α) (x : α) (m : Nat) :=
  (∃ y, Run E x y m) ∧ BoundedBy E x m

theorem BoundedBy.maximum (h : BoundedBy E x B) : ∃ m, Exact E x m := by
  obtain ⟨m, p, peak⟩ := has_max (P := fun n => ∃ y, Run E x y n) (B := B)
    ⟨_, .stop x⟩ (fun _ ⟨_, q⟩ => h q)
  exact ⟨m, p, fun _ _ q => peak _ ⟨_, q⟩⟩

/-- All bounded systems have a least credit assignment, given on each
reachable state by an attained maximum. Finiteness is unnecessary here. -/
theorem exact_credit (h : BoundedBy E s B) :
    ∃ r, Credit E s r ∧ r s ≤ B ∧
      (∀ x, Reach E s x → Exact E x (r x)) ∧
      (∀ r', Credit E s r' → ∀ x, Reach E s x → r x ≤ r' x) := by
  classical
  have choose (x : α) : ∃ m, Reach E s x → Exact E x m := by
    by_cases yes : Reach E s x
    · obtain ⟨a, enter⟩ := yes
      have localBound : BoundedBy E x B := by
        intro y c p
        have := h (enter.append p)
        omega
      obtain ⟨m, hm⟩ := localBound.maximum
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun rx => (yes rx).elim⟩
  let r := fun x => Classical.choose (choose x)
  have best : ∀ x, Reach E s x → Exact E x (r x) :=
    fun x => Classical.choose_spec (choose x)
  refine ⟨r, ?_, ?_, best, ?_⟩
  · intro x w y rx e
    obtain ⟨_, p⟩ := (best y (rx.next e)).1
    exact (best x rx).2 (.step e p)
  · obtain ⟨_, p⟩ := (best s here).1
    exact h p
  · intro other valid x rx
    obtain ⟨_, p⟩ := (best x rx).1
    have := valid.along rx p
    omega

theorem budget_iff : BoundedBy E s B ↔ ∃ r, Credit E s r ∧ r s ≤ B := by
  constructor
  · intro h
    obtain ⟨r, valid, fits, _⟩ := exact_credit h
    exact ⟨r, valid, fits⟩
  · rintro ⟨_, valid, fits⟩
    exact valid.bounds fits

theorem cycle_free_iff_credit (cov : Covers E s states) (cap : Cap E s W) :
    ¬PositiveCycle E s ↔ ∃ r, Credit E s r := by
  constructor
  · intro no
    have b := bound_of_no_return cov cap (fun p => no (paidReturn_iff_cycle.mp p))
    obtain ⟨r, valid, _⟩ := budget_iff.mp b
    exact ⟨r, valid⟩
  · rintro ⟨r, valid⟩ cycle
    obtain ⟨_, _, path, gt⟩ := (price_of_honesty cov cap).mpr cycle (r s)
    exact Nat.not_lt_of_ge (valid.bounds (Nat.le_refl _) path) gt

/-! ## Exact unit thresholds and examples -/

/-- With unit charges, no intermediate integer cost can be skipped. -/
theorem Run.cut (p : Run E x y c) (cap : Cap E x 1) (le : d ≤ c) :
    ∃ z, Run E x z d := by
  induction p generalizing d with
  | stop =>
    have : d = 0 := by omega
    subst d
    exact ⟨_, .stop _⟩
  | @step x u y w c edge _ ih =>
    by_cases zero : d = 0
    · subst d
      exact ⟨_, .stop _⟩
    have reach : Reach E x u := ⟨_, single edge⟩
    have one := cap here edge
    obtain ⟨z, q⟩ := ih (d := d-w) (fun _ _ _ r => cap (reach.trans r)) (by omega)
    have out := Run.step edge q
    rw [Nat.add_sub_of_le (by omega : w ≤ d)] at out
    exact ⟨z, out⟩

theorem exact_threshold (cov : Covers E s states) (cap : Cap E s 1) :
    PositiveCycle E s ↔ ∃ y, Run E s y states.length := by
  rw [← price_of_honesty cov cap, unit_threshold cov cap]
  constructor
  · rintro ⟨_, _, p, le⟩
    exact p.cut cap le
  · rintro ⟨y, p⟩
    exact ⟨y, _, p, Nat.le_refl _⟩

/-- n+1 states numbered 0,...,n. Each positive state can spend W to
move down one level. At zero, it may keep taking free steps. -/
def Countdown (W n : Nat) : Edges Nat := fun a w b =>
  (a ≤ n ∧ a = b+1 ∧ w = W) ∨ (a = 0 ∧ b = 0 ∧ w = 0)

theorem countdown_run (n : Nat) (k : Nat) (hk : k ≤ n) : Run (Countdown W n) k 0 (k*W) := by
  induction k with
  | zero => simpa using Run.stop (E := Countdown W n) 0
  | succ k ih =>
    have step : Countdown W n (k+1) W k := Or.inl ⟨hk, rfl, rfl⟩
    rw [Nat.succ_mul, Nat.add_comm (k*W) W]
    exact .step step (ih (by omega))

theorem countdown_credit (W n : Nat) : Credit (Countdown W n) n (fun k => k*W) := by
  intro a w b _ e
  rcases e with ⟨_, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · change w + b*w ≤ (b+1)*w
    rw [Nat.succ_mul, Nat.add_comm]
    exact Nat.le_refl _
  · simp

/-- The worst-case ceiling (number of states minus one) times W is attained
for every positive number of states, even with an unlimited free loop. -/
theorem sharp (W n : Nat) :
    Covers (Countdown W n) n (List.range (n+1)) ∧
    Cap (Countdown W n) n W ∧
    Exact (Countdown W n) n (n*W) ∧
    Countdown W n 0 0 0 := by
  refine ⟨?_, ?_, ⟨⟨0, countdown_run n n (Nat.le_refl _)⟩,
    (countdown_credit W n).bounds (Nat.le_refl _)⟩, Or.inr ⟨rfl, rfl, rfl⟩⟩
  · intro b r
    obtain ⟨c, p⟩ := r
    have sub {x y k} (run : Run (Countdown W n) x y k) : y ≤ x := by
      induction run with
      | stop => exact Nat.le_refl _
      | step e _ ih =>
        rcases e with ⟨_, h, _⟩ | ⟨h, h', _⟩ <;> omega
    exact List.mem_range.mpr (Nat.lt_succ_of_le (sub p))
  · intro a w b _ e
    rcases e with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega

/-! ## A single-use allowance and a failed substitute -/

/-- At most one charge on every run is equivalent to a single Boolean
label per state. A charge spends true, and no step can restore it.
The bit is a certificate on the existing states, not a memory lower bound. -/
theorem one_bit_iff :
    BoundedBy E s 1 ↔ ∃ bit : α → Bool, Credit E s (fun x => (bit x).toNat) := by
  constructor
  · intro h
    obtain ⟨r, valid, fits⟩ := budget_iff.mp h
    let bit := fun x => decide (r x = 1)
    have agrees (x) (reach : Reach E s x) : (bit x).toNat = r x := by
      obtain ⟨c, p⟩ := reach
      have := valid.along here p
      rcases (show r x = 0 ∨ r x = 1 by omega) with hx | hx <;> simp [bit, hx]
    refine ⟨bit, ?_⟩
    intro x w y rx edge
    change w + (bit y).toNat ≤ (bit x).toNat
    rw [agrees x rx, agrees y (rx.next edge)]
    exact valid rx edge
  · rintro ⟨bit, valid⟩
    exact valid.bounds (Bool.toNat_le _)

/-- There must be a free turn between charged turns. -/
def Pause : Edges Bool := fun x w y =>
  (x = false ∧ w = 1 ∧ y = true) ∨ (x = true ∧ w = 0 ∧ y = false)

theorem no_consecutive_charges {a b c : Bool} {p q : Nat}
    (e : Pause a p b) (f : Pause b q c) : p + q = 1 := by
  rcases e with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
    rcases f with ⟨h, rfl, _⟩ | ⟨h, rfl, _⟩ <;> simp_all

theorem pause_unbounded : Unbounded Pause false := by
  have pay : Pause false 1 true := Or.inl ⟨rfl, rfl, rfl⟩
  have free : Pause true 0 false := Or.inr ⟨rfl, rfl, rfl⟩
  exact unbounded_of_return ⟨false, true, 1, here, pay, by decide, 0, single free⟩

end PriceOfHonesty
