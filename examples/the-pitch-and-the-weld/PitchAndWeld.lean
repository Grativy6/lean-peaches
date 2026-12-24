import Std

/-!
# The Pitch and the Weld · Peachédex, Gen 2
Question from Chris Pang. Lean workshop by Hearthline (ChatGPT).
Standalone edition. Run with Lean 4.37.0-rc1 and no Mathlib.
The eight modules from the portable edition follow in dependency order.
-/

/-! ## Bench -/
/-! Every job has one stable truth under the agreed conditions.
    The error limits apply across the whole log. -/
namespace Peaches

structure Log (n : Nat) where
  yes : Fin n → Nat
  no : Fin n → Nat

def Total {n : Nat} (f : Fin n → Nat) : Nat := ((List.finRange n).map f).sum

def Fits {n : Nat} (a b : Nat) (s : Log n) (w : Fin n → Bool) : Prop :=
  Total (fun i => if w i then s.no i else 0) ≤ a ∧
  Total (fun i => if w i then 0 else s.yes i) ≤ b

def Able {n : Nat} (w : Fin n → Bool) : Prop := ∀ i, w i = true

theorem total_const (n k : Nat) : Total (n := n) (fun _ => k) = n * k := by
  simp [Total, List.map_const', List.sum_replicate_nat]

variable {n a b : Nat}

theorem total_mono {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) : Total f ≤ Total g := by
  unfold Total
  induction List.finRange n with
  | nil => exact Nat.le_refl _
  | cons i l ih => simpa only [List.map_cons, List.sum_cons] using Nat.add_le_add (h i) ih

theorem total_add (f g : Fin n → Nat) : Total (fun i => f i + g i) = Total f + Total g := by
  unfold Total
  induction List.finRange n with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem total_single (j : Fin n) (f : Fin n → Nat) :
    Total (fun i => if i = j then f i else 0) = f j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      simp [Total, List.finRange_succ, Function.comp_def, Fin.succ_ne_zero, List.map_const', List.sum_replicate_nat]
    | succ j =>
      simpa [Total, List.finRange_succ, Function.comp_def, Ne.symm (Fin.succ_ne_zero j)]
        using ih j (f ∘ Fin.succ)

theorem le_total (f : Fin n → Nat) (i : Fin n) : f i ≤ Total f := by
  have bound : Total (fun j => if j = i then f j else 0) ≤ Total f :=
    total_mono (by intro j; split <;> simp)
  rwa [total_single] at bound

variable {s : Log n}

theorem fits_all : Fits a b s (fun _ => true) ↔ Total s.no ≤ a := by
  simp [Fits, total_const]

theorem able_possible : (∃ w, Fits a b s w ∧ Able w) ↔ Total s.no ≤ a := by
  constructor
  · rintro ⟨w, fit, full⟩
    have eq : w = fun _ => true := funext full
    exact fits_all.mp (eq ▸ fit)
  · exact fun h => ⟨_, fits_all.mpr h, fun _ => rfl⟩

def exceptOne (j : Fin n) (i : Fin n) : Bool := decide (i ≠ j)

/-- Spend false passes on just one job. Its failures now need no excuse. -/
theorem rival {i : Fin n} (hn : Total s.no ≤ a) (hy : s.yes i ≤ b) :
    Fits a b s (exceptOne i) ∧ ¬ Able (exceptOne i) := by
  refine ⟨⟨Nat.le_trans (total_mono ?_) hn, ?_⟩, ?_⟩
  · intro j
    split <;> simp
  · have cost : (fun j => if exceptOne i j then 0 else s.yes j) =
          (fun j => if j = i then s.yes j else 0) := by
      funext j
      by_cases e : j = i <;> simp [exceptOne, e]
    rwa [cost, total_single]
  · intro all
    have := all i
    simp [exceptOne] at this

theorem two_worlds : ((∃ w, Fits a b s w ∧ Able w) ∧ (∃ w, Fits a b s w ∧ ¬ Able w)) ↔
    (Total s.no ≤ a ∧ ∃ i, s.yes i ≤ b) := by
  rw [able_possible]
  constructor
  · rintro ⟨ok, w, fit, fail⟩
    obtain ⟨i, weak⟩ := Classical.not_forall.mp fail
    have h := Nat.le_trans (le_total _ i) fit.2
    simp only [weak] at h
    exact ⟨ok, i, h⟩
  · rintro ⟨ok, i, little⟩
    exact ⟨ok, _, rival ok little⟩

end Peaches

/-! ## Fixed -/
/-!
# A test schedule chosen before the first answer

Each entry of a panel fixes the number of trials of that task. A shared
error allowance is costly here. Before seeing the answers, every task has
to be ready for all the mistakes to pile up on that task alone.
-/

namespace Peaches.Fixed

variable {n a b : Nat}

/-- The order of the trials is immaterial for fixed panels.
Any split can be arranged in the prescribed slots for each task. -/
def Realizes (p : Fin n → Nat) (s : Log n) : Prop :=
  ∀ i, s.yes i + s.no i = p i

/-- No single record on this panel has both kinds of explanation. -/
def Separates (a b : Nat) (p : Fin n → Nat) : Prop :=
  ∀ s, Realizes p s →
    ¬ ((∃ w, Fits a b s w ∧ Able w) ∧ (∃ w, Fits a b s w ∧ ¬ Able w))

/-- Concentrate all possibly false failures on one under-tested task.
Give it up to b passes and pass every trial on the other tasks. -/
theorem collision {p : Fin n → Nat} (j : Fin n) (short : p j ≤ a + b) :
    ∃ s, Realizes p s ∧
      (∃ w, Fits a b s w ∧ Able w) ∧ (∃ w, Fits a b s w ∧ ¬ Able w) := by
  let neg := fun i => if i = j then p i - b else 0
  let s : Log n := ⟨fun i => p i - neg i, neg⟩
  refine ⟨s, ?_, two_worlds.mpr ⟨?_, j, ?_⟩⟩
  · intro i
    change p i - neg i + neg i = p i
    apply Nat.sub_add_cancel
    unfold neg
    split <;> omega
  · change Total neg ≤ a
    rw [show Total neg = p j - b from total_single j (fun i => p i - b)]
    omega
  · simp only [s, neg, ite_true]
    omega

/-- Necessary and sufficient coverage, including a panel with no tasks. -/
theorem separates_iff {p : Fin n → Nat} :
    Separates a b p ↔ ∀ i, a + b + 1 ≤ p i := by
  constructor
  · intro good j
    apply Decidable.byContradiction
    intro h
    obtain ⟨s, slots, both⟩ := collision (a := a) (b := b) (p := p) j (by omega)
    exact good s slots both
  · intro cover s slots both
    obtain ⟨limited, j, passes⟩ := two_worlds.mp both
    have fails := Nat.le_trans (le_total s.no j) limited
    have size := slots j
    have enough := cover j
    omega

/-- Exact budget threshold. A uniform panel meets it with equality. -/
theorem budget_iff {budget : Nat} :
    (∃ p : Fin n → Nat, Separates a b p ∧ Total p ≤ budget) ↔
      n * (a + b + 1) ≤ budget := by
  constructor
  · rintro ⟨p, hp, cost⟩
    rw [← total_const]
    exact Nat.le_trans (total_mono (separates_iff.mp hp)) cost
  · intro h
    exact ⟨fun _ => a + b + 1, separates_iff.mpr (fun _ => Nat.le_refl _),
      by rwa [total_const]⟩

private theorem excess {p : Fin n → Nat} {k : Nat} (h : ∀ i, k ≤ p i) :
    Total p = n * k + Total (fun i => p i - k) := by
  rw [← total_const, ← total_add]
  apply congrArg Total
  funext i
  exact (Nat.add_sub_of_le (h i)).symm

/-- Every minimum panel is balanced. A spare trial at one task cannot
compensate for a deficit at another. -/
theorem unique_optimum {p : Fin n → Nat} :
    (Separates a b p ∧ Total p = n * (a + b + 1)) ↔ p = (fun _ => a + b + 1) := by
  constructor
  · rintro ⟨good, cost⟩
    have cover := separates_iff.mp good
    have decomp := excess cover
    funext i
    have lo := cover i
    have hi := le_total (fun j => p j - (a + b + 1)) i
    omega
  · rintro rfl
    exact ⟨separates_iff.mpr (fun _ => Nat.le_refl _), total_const _ _⟩

end Peaches.Fixed

/-! ## Live -/
/-! An adaptive strategy can stop when both answers no longer survive.
An inconsistent log has no live branch and earns no verdict. -/
namespace Peaches.Live
variable {n a b k : Nat} {s : Log n}

def Both (a b : Nat) (s : Log n) : Prop :=
  (∃ w, Fits a b s w ∧ Able w) ∧ (∃ w, Fits a b s w ∧ ¬ Able w)

def mark (i j : Fin n) : Nat := if j = i then 1 else 0
def pass (s : Log n) (i : Fin n) : Log n :=
  ⟨fun j => s.yes j + mark i j, s.no⟩
def miss (s : Log n) (i : Fin n) : Log n :=
  ⟨s.yes, fun j => s.no j + mark i j⟩
def empty (n : Nat) : Log n := ⟨fun _ => 0, fun _ => 0⟩

/-- A deterministic decision tree with worst-case depth at most k.
Both continuations are available before the test is observed. -/
def Can (a b : Nat) (s : Log n) : Nat → Prop
  | 0 => ¬ Both a b s
  | k+1 => ¬ Both a b s ∨ ∃ i, Can a b (pass s i) k ∧ Can a b (miss s i) k

def debt (b : Nat) (s : Log n) : Nat := Total (fun j => b + 1 - s.yes j)
def remaining (a b : Nat) (s : Log n) : Nat := a - Total s.no + debt b s

theorem mark_one (i : Fin n) : Total (mark i) = 1 := total_single i (fun _ => 1)

theorem miss_count (i : Fin n) :
    Total (miss s i).no = Total s.no + 1 := by
  change Total (fun j => s.no j + mark i j) = _
  rw [total_add, mark_one]

theorem pass_cost (i : Fin n) :
    debt b (pass s i) + (if s.yes i ≤ b then 1 else 0) = debt b s := by
  unfold debt
  rw [show (if s.yes i ≤ b then 1 else 0) =
    Total (fun j => if j = i then (if s.yes j ≤ b then 1 else 0) else 0) from
      (total_single i (fun j => if s.yes j ≤ b then 1 else 0)).symm, ← total_add]
  apply congrArg Total
  funext j
  by_cases e : j = i
  · subst j
    simp only [pass, mark, ite_true]
    split <;> omega
  · simp [pass, mark, e]

theorem live_iff : Both a b s ↔ Total s.no ≤ a ∧ 0 < debt b s := by
  rw [Both, two_worlds]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨i, hi⟩
    have bound := le_total (fun j => b + 1 - s.yes j) i
    unfold debt
    omega
  · intro pos
    apply Classical.byContradiction
    intro none
    have eq : (fun j => b + 1 - s.yes j) = fun _ => 0 := by
      funext j
      have big : ¬s.yes j ≤ b := fun h => none ⟨j,h⟩
      omega
    simp [debt, eq, total_const] at pos

theorem stop (done : ¬ Both a b s) (fuel : Nat) : Can a b s fuel := by
  cases fuel with
  | zero => exact done
  | succ => exact Or.inl done

theorem lower (strategy : Can a b s k) (live : Both a b s) :
    remaining a b s ≤ k := by
  induction k generalizing s with
  | zero => exact False.elim (strategy live)
  | succ k ih =>
    rw [Can] at strategy
    obtain ⟨i, yes, no⟩ := strategy.resolve_left (fun f => f live)
    obtain ⟨cap, pos⟩ := live_iff.mp live
    unfold remaining
    by_cases spare : Total s.no < a
    · have keep : Both a b (miss s i) := live_iff.mpr ⟨by rw [miss_count]; omega, pos⟩
      have bound := ih no keep
      unfold remaining at bound
      rw [miss_count] at bound
      change a - (Total s.no + 1) + debt b s ≤ k at bound
      omega
    · have cost := pass_cost (b := b) (s := s) i
      by_cases left : 0 < debt b (pass s i)
      · have bound := ih yes (live_iff.mpr ⟨cap, left⟩)
        change a - Total s.no + debt b (pass s i) ≤ k at bound
        split at cost <;> omega
      · split at cost <;> omega

theorem upper (fuel : Both a b s → remaining a b s ≤ k) :
    Can a b s k := by
  induction k generalizing s with
  | zero =>
    rw [Can]
    intro live
    have pos := (live_iff.mp live).2
    have lim := fuel live
    unfold remaining at lim
    omega
  | succ k ih =>
    by_cases live : Both a b s
    · have lim := fuel live
      obtain ⟨_, i, little⟩ := two_worlds.mp live
      rw [Can]
      refine Or.inr ⟨i, ih ?_, ih ?_⟩
      · intro _
        have cost := pass_cost (s := s) (b := b) i
        rw [ite_eq_left little] at cost
        change a - Total s.no + debt b (pass s i) ≤ k
        unfold remaining at lim
        omega
      · intro openBranch
        have still := (live_iff.mp openBranch).1
        unfold remaining at *
        rw [miss_count] at still ⊢
        change a - (Total s.no + 1) + debt b s ≤ k
        omega
    · exact stop live _

/-- The exact worst-case cost of finishing any live, partially completed audit. -/
theorem cost_iff : Can a b s k ↔ (Both a b s → remaining a b s ≤ k) :=
  ⟨lower, upper⟩

/-- Every, and only, under-covered task can begin a shortest worst-case strategy. -/
theorem optimal_first (live : Both a b s) (i : Fin n) :
    (Can a b (pass s i) (remaining a b s - 1) ∧
     Can a b (miss s i) (remaining a b s - 1)) ↔ s.yes i ≤ b := by
  have cost := pass_cost (b := b) (s := s) i
  obtain ⟨cap, pos⟩ := live_iff.mp live
  constructor
  · rintro ⟨after, _⟩
    apply Decidable.byContradiction
    intro extra
    rw [ite_eq_right extra, Nat.add_zero] at cost
    have keep : Both a b (pass s i) := live_iff.mpr ⟨cap, by omega⟩
    have lim := lower after keep
    change a - Total s.no + debt b (pass s i) ≤ remaining a b s - 1 at lim
    unfold remaining at lim
    omega
  · intro under
    rw [ite_eq_left under] at cost
    constructor
    · apply upper
      intro _
      change a - Total s.no + debt b (pass s i) ≤ remaining a b s - 1
      unfold remaining
      omega
    · apply upper
      intro after
      have bound := (live_iff.mp after).1
      unfold remaining
      rw [miss_count] at bound ⊢
      change a - (Total s.no + 1) + debt b s ≤ a - Total s.no + debt b s - 1
      omega

theorem start_iff (positive : 0 < n) :
    Can a b (empty n) k ↔ n * (b+1) + a ≤ k := by
  have live : Both a b (empty n) :=
    two_worlds.mpr ⟨by simp [empty, total_const], ⟨0, positive⟩, Nat.zero_le _⟩
  rw [cost_iff, imp_iff_right live]
  simp [remaining, empty, debt, total_const, Nat.add_comm]

/-- If there are no jobs, no work observations are needed. -/
theorem zero_jobs : Can a b (empty 0) k := by
  apply stop
  intro live
  obtain ⟨_, i, _⟩ := two_worlds.mp live
  exact Fin.elim0 i

end Peaches.Live

/-! ## Hearing -/
/-!
# The pitch and the weld

A person may have both capacities. A record may have multiple explanations.
A causal switch compares two potential votes at the same decision point.
An earlier vote or a second judge has no automatic right to stand in for
that missing control.
-/
namespace Peaches.Hearing

/-- A record can have many origins. No probability measure or independence
    assumption is needed for the separation theorem. -/
def Identifies {W R V : Type} (produces : W → R → Prop) (target : W → V) : Prop :=
  ∃ decode : R → Option V, ∀ w r, produces w r → decode r = some (target w)

theorem separation_iff {W R V : Type} (produces : W → R → Prop) (target : W → V) :
    Identifies produces target ↔
    ∀ x y r, produces x r → produces y r → target x = target y := by
  constructor
  · rintro ⟨d, readBack⟩ x y r hx hy
    exact Option.some.inj ((readBack x r hx).symm.trans (readBack y r hy))
  · intro same
    classical
    let d := fun r => if h : ∃ w, produces w r then some (target (Classical.choose h)) else none
    refine ⟨d, fun w r hw => ?_⟩
    have h : ∃ v, produces v r := ⟨w, hw⟩
    dsimp [d]
    rw [dite_eq_left h]
    exact congrArg some (same _ _ r (Classical.choose_spec h) hw)

structure Audience where
  silent : Bool
  pitch : Bool

def Won (v : Audience) : Bool := !v.silent && v.pitch

/-- Without structural restrictions, a yes after the pitch never forces a
    switch. A no after it rules out this direction of influence. -/
theorem heard_only (z : Bool) :
    (∀ x y : Audience, x.pitch = z → y.pitch = z → Won x = Won y) ↔ z = false := by
  constructor
  · intro agree
    have h := agree ⟨false,z⟩ ⟨true,z⟩ rfl rfl
    simpa [Won] using h
  · rintro rfl x y hx hy
    simp [Won,hx,hy]

/-- A complete record of the pitch and an earlier rejection can coexist
    with either causal answer, even under monotonicity. -/
theorem same_speech {T : Type} (speech : T) :
    ∃ x y : Audience, (speech, false, x.pitch) = (speech, false, y.pitch) ∧
      (x.silent = true → x.pitch = true) ∧ (y.silent = true → y.pitch = true) ∧
      Won x = true ∧ Won y = false :=
  ⟨⟨false,true⟩, ⟨true,true⟩, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩

structure Ballots where
  silent : Option Bool
  pitch : Option Bool

def agrees (o : Option Bool) (v : Bool) : Prop := o = none ∨ o = some v

def Accepts (r : Ballots) (v : Audience) : Prop :=
  agrees r.silent v.silent ∧ agrees r.pitch v.pitch

def SettlesVote (r : Ballots) : Prop :=
  r.silent = some true ∨ r.pitch = some false ∨
    (r.silent = some false ∧ r.pitch = some true)

theorem vote_live (r : Ballots) : ∃ v, Accepts r v := by
  obtain ⟨c,p⟩ := r
  exact ⟨⟨c.getD false, p.getD false⟩, by cases c <;> cases p <;> simp [Accepts,agrees]⟩

theorem vote_iff (r : Ballots) :
    (∀ x y, Accepts r x → Accepts r y → Won x = Won y) ↔ SettlesVote r := by
  constructor
  · intro h
    by_cases c : r.silent = some true
    · exact Or.inl c
    by_cases p : r.pitch = some false
    · exact Or.inr (Or.inl p)
    have hc : agrees r.silent false := by
      unfold agrees
      cases eq : r.silent with
      | none => exact Or.inl rfl
      | some b => cases b with
        | false => exact Or.inr rfl
        | true => exact (c eq).elim
    have hp : agrees r.pitch true := by
      unfold agrees
      cases eq : r.pitch with
      | none => exact Or.inl rfl
      | some b => cases b with
        | true => exact Or.inr rfl
        | false => exact (p eq).elim
    have yes : Accepts r ⟨false,true⟩ := ⟨hc,hp⟩
    refine Or.inr (Or.inr ⟨hc.resolve_left ?_, hp.resolve_left ?_⟩)
    · intro blind
      exact Bool.noConfusion (h _ ⟨true,true⟩ yes ⟨Or.inl blind,hp⟩)
    · intro blind
      exact Bool.noConfusion (h _ ⟨false,false⟩ yes ⟨hc,Or.inl blind⟩)
  · intro settled x y hx hy
    rcases settled with c | p | ⟨c,p⟩ <;>
      simp_all [Accepts, agrees, Won] <;> grind

end Peaches.Hearing

/-! ## Hall -/
/-!
# The same number of hands

For a fixed audience suppose we know both potential approval totals,
with and without the pitch, but have lost the individual pairing.
These are hypothetical totals for the same people under matched conditions.
Ordinary sequential votes need not provide this information.
-/
namespace Peaches.Hall
open Hearing

/-- The rows are the two silent votes and the columns the two pitched votes.
     Each cell counts people with one pair of potential votes. -/
structure Table where
  neither : Nat
  gain : Nat
  loss : Nat
  both : Nat

def Shows (t : Table) (size silent pitch : Nat) : Prop :=
  t.neither + t.gain + t.loss + t.both = size ∧
  t.loss + t.both = silent ∧ t.gain + t.both = pitch

def Possible (size silent pitch k : Nat) : Prop :=
  ∃ t, Shows t size silent pitch ∧ t.gain = k

def realize (t : Table) : List Audience :=
  List.replicate t.neither ⟨false,false⟩ ++
  List.replicate t.gain ⟨false,true⟩ ++
  List.replicate t.loss ⟨true,false⟩ ++
  List.replicate t.both ⟨true,true⟩

def count (f : Audience → Bool) (xs : List Audience) : Nat :=
  (xs.map (fun v => (f v).toNat)).sum

theorem realized (t : Table) (size silent pitch : Nat) (s : Shows t size silent pitch) :
    (realize t).length = size ∧ count Audience.silent (realize t) = silent ∧
    count Audience.pitch (realize t) = pitch ∧ count Won (realize t) = t.gain := by
  simp [realize, count, Won, List.sum_append, List.sum_replicate_nat]
  unfold Shows at s
  omega

variable {n c p k : Nat}

/-- Exact range. Every integer in this interval has a concrete table. -/
theorem range_iff (hc : c ≤ n) (hp : p ≤ n) :
    Possible n c p k ↔ p - c ≤ k ∧ k ≤ min p (n-c) := by
  constructor
  · rintro ⟨t, ⟨sz,base,heard⟩,eq⟩
    omega
  · rintro ⟨lo,hi⟩
    refine ⟨⟨n-c-k,k,c+k-p,p-k⟩, ?_, rfl⟩
    simp only [Shows]
    omega

theorem at_least_one (hc : c ≤ n) (hp : p ≤ n) :
    (∀ k, Possible n c p k → 0 < k) ↔ c < p := by
  simp only [range_iff hc hp]
  constructor
  · intro all
    have := all (p-c) (by omega)
    omega
  · intro h k hk
    omega

theorem unique_count (hc : c ≤ n) (hp : p ≤ n) :
    (∀ j k, Possible n c p j → Possible n c p k → j = k) ↔
      c = 0 ∨ c = n ∨ p = 0 ∨ p = n := by
  simp only [range_iff hc hp]
  constructor
  · intro all
    have := all (p-c) (min p (n-c)) (by omega) (by omega)
    omega
  · intro ext j k hj hk
    omega

/-- If no one can turn away, the difference alone suffices. -/
theorem no_backlash {t : Table} (s : Shows t n c p) (h : t.loss = 0) :
    c ≤ p ∧ t.gain = p - c := by
  unfold Shows at s
  omega

theorem same_hands_count :
    Possible 4 2 2 0 ∧ Possible 4 2 2 1 ∧ Possible 4 2 2 2 := by
  simp only [range_iff (n := 4) (c := 2) (p := 2) (by decide) (by decide)]
  decide

theorem table_of_people (xs : List Audience) :
    Possible xs.length (count Audience.silent xs) (count Audience.pitch xs) (count Won xs) := by
  refine ⟨⟨count (fun v => !v.silent && !v.pitch) xs, count Won xs,
    count (fun v => v.silent && !v.pitch) xs, count (fun v => v.silent && v.pitch) xs⟩,
    ?_, rfl⟩
  simp only [Shows, count, Won]
  induction xs with
  | nil => decide
  | cons v vs ih =>
    obtain ⟨s,p⟩ := v
    cases s <;> cases p <;> simp only [List.map_cons, List.sum_cons, List.length_cons,
      Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
      Bool.toNat_false, Bool.toNat_true] <;> omega

theorem people_iff (hc : c ≤ n) (hp : p ≤ n) :
    (∃ xs, xs.length = n ∧ count Audience.silent xs = c ∧
      count Audience.pitch xs = p ∧ count Won xs = k) ↔
      p - c ≤ k ∧ k ≤ min p (n-c) := by
  rw [← range_iff hc hp]
  constructor
  · rintro ⟨xs,rfl,rfl,rfl,rfl⟩
    exact table_of_people xs
  · rintro ⟨t,h,rfl⟩
    exact ⟨_,realized t n c p h⟩

end Peaches.Hall

/-! ## Verdict -/
/-! A fitted work table and a fitted audience may be paired arbitrarily.
    This is a substantive scope choice. It forbids using charm as a proxy
    for work or the converse. -/
namespace Peaches.Verdict
open Hearing
variable {n a b : Nat} {s : Log n}

def Coherent (a b : Nat) (s : Log n) := ∃ w, Fits a b s w
def Covered (b : Nat) (s : Log n) := ∀ i, b < s.yes i

theorem forced_yes (real : Coherent a b s) :
    (∀ w, Fits a b s w → Able w) ↔ Covered b s := by
  constructor
  · intro all i
    obtain ⟨w, fit⟩ := real
    have enough := able_possible.mp ⟨w,fit,all w fit⟩
    apply Nat.lt_of_not_ge
    intro small
    obtain ⟨other, lacks⟩ := rival enough small
    exact lacks (all _ other)
  · intro cover w fit i
    apply Decidable.byContradiction
    intro weak
    have h := Nat.le_trans (le_total _ i) fit.2
    simp only [weak] at h
    exact Nat.not_le.mpr (cover i) h

theorem forced_no :
    (Coherent a b s ∧ ∀ w, Fits a b s w → ¬ Able w) ↔
    Coherent a b s ∧ a < Total s.no := by
  refine and_congr_right fun _ => ?_
  rw [← Nat.not_le, ← able_possible]
  exact ⟨fun h ⟨w,fit,ok⟩ => h _ fit ok, fun h w fit ok => h ⟨w,fit,ok⟩⟩

/-- No amount of work elsewhere recovers a missing test on this model. -/
theorem open_job (i : Fin n) (light : s.yes i ≤ b) (few : Total s.no ≤ a) :
    Fits a b s (fun _ => true) ∧ Fits a b s (exceptOne i) ∧ ¬ Able (exceptOne i) :=
  ⟨fits_all.mpr few, rival few light⟩

theorem unbounded_rehearsal (i : Fin n) (few : Total s.no ≤ a) :
    ∃ b, Live.Both a b s :=
  ⟨s.yes i, two_worlds.mpr ⟨few,i,Nat.le_refl _⟩⟩

def KnowBoth (a b : Nat) (s : Log n) (r : Ballots) : Prop :=
  Coherent a b s ∧ ∀ u v x y, Fits a b s u → Fits a b s v →
    Accepts r x → Accepts r y → ((Able u ↔ Able v) ∧ Won x = Won y)

/-- Exact answer for partial work records and partial control information.
    Neither room can settle a live split in the other room. -/
theorem both_iff (r : Ballots) :
    KnowBoth a b s r ↔ Coherent a b s ∧
      (a < Total s.no ∨ Covered b s) ∧ SettlesVote r := by
  constructor
  · rintro ⟨real,h⟩
    obtain ⟨z, hz⟩ := vote_live r
    refine ⟨real, ?_, (vote_iff r).mp ?_⟩
    · by_cases many : a < Total s.no
      · exact Or.inl many
      · have full := (fits_all (b := b)).mpr (Nat.le_of_not_gt many)
        exact Or.inr ((forced_yes real).mp (fun w fit =>
          (h _ _ _ _ full fit hz hz).1.mp (fun _ => rfl)))
    · obtain ⟨u,hu⟩ := real
      exact fun x y hx hy => (h _ _ x y hu hu hx hy).2
  · rintro ⟨real,work,voice⟩
    refine ⟨real, fun u v x y hu hv hx hy => ⟨?_, (vote_iff r).mpr voice x y hx hy⟩⟩
    rcases work with many | cover
    · have no := (forced_no.mpr ⟨real,many⟩).2
      exact iff_of_false (no u hu) (no v hv)
    · have yes := (forced_yes real).mpr cover
      exact iff_of_true (yes u hu) (yes v hv)

/-- Keep the speech, the favorable vote and the entire audit log unchanged.
The four profiles are obtained by independently varying one job and one vote. -/
theorem four_profiles (split : Live.Both a b s) :
    ∀ skill effect : Bool, ∃ w x, Fits a b s w ∧ x.pitch = true ∧
      (Able w ↔ skill = true) ∧ Won x = effect := by
  intro skill effect
  have work : ∃ w, Fits a b s w ∧ (Able w ↔ skill = true) := by
    cases skill with
    | true =>
      obtain ⟨w,hw,good⟩ := split.1
      exact ⟨w,hw,iff_of_true good rfl⟩
    | false =>
      obtain ⟨w,hw,weak⟩ := split.2
      exact ⟨w,hw,iff_of_false weak (by decide)⟩
  obtain ⟨w,fit,ok⟩ := work
  exact ⟨w,⟨!effect,true⟩,fit,rfl,ok, by cases effect <;> rfl⟩

theorem four_jobs :
    (∀ k, (∃ p : Fin 4 → Nat, Fixed.Separates 1 1 p ∧ Total p ≤ k) ↔ 12 ≤ k) ∧
    (∀ k, Live.Can 1 1 (Live.empty 4) k ↔ 9 ≤ k) :=
  ⟨fun _ => Fixed.budget_iff, fun _ => Live.start_iff (by decide)⟩

end Peaches.Verdict

/-! ## Encore -/
/-! A worked receipt. Seven passes, one failure, applause. -/
namespace Peaches.Encore
open Hearing Verdict Live

variable {n a b : Nat} {s : Log n}

/-- With a favorable vote and no control, retaining all four profiles
    is equivalent to a live split on the bench. -/
theorem all_four_iff :
    (∀ skill effect : Bool, ∃ w x, Fits a b s w ∧ x.pitch = true ∧
      (Able w ↔ skill = true) ∧ Won x = effect) ↔
      (Total s.no ≤ a ∧ ∃ i, s.yes i ≤ b) := by
  rw [← two_worlds]
  constructor
  · intro h
    obtain ⟨u, _, hu, _, full, _⟩ := h true true
    obtain ⟨v, _, hv, _, weakTable, _⟩ := h false true
    exact ⟨⟨u,hu,full.mpr rfl⟩, ⟨v,hv,fun hv' => Bool.noConfusion (weakTable.mp hv')⟩⟩
  · exact four_profiles

/-- Precisely when a single further trial can settle a genuinely open job verdict. -/
theorem last_trial (live : Both a b s) :
    Can a b s 1 ↔ Total s.no = a ∧ debt b s = 1 := by
  rw [cost_iff, imp_iff_right live, remaining]
  obtain ⟨x,y⟩ := live_iff.mp live
  omega

def seven : Log 4 :=
  ⟨fun i => if i = 3 then 1 else 2, fun i => if i = 3 then 1 else 0⟩

theorem split_seven : Both 1 1 seven :=
  two_worlds.mpr ⟨by decide, 3, by decide⟩

theorem nine_only_if_right (i : Fin 4) :
    (Can 1 1 (pass seven i) 0 ∧ Can 1 1 (miss seven i) 0) ↔ i = 3 := by
  have eq : remaining 1 1 seven - 1 = 0 := by decide
  have good := optimal_first split_seven i
  rw [eq] at good
  rw [good]
  by_cases e : i = 3 <;> simp [seven,e]

theorem ninth_pass :
    Coherent 1 1 (pass seven 3) ∧ ∀ w, Fits 1 1 (pass seven 3) w → Able w := by
  have real : Coherent 1 1 (pass seven 3) := ⟨_,fits_all.mpr (by decide)⟩
  refine ⟨real, (forced_yes real).mpr ?_⟩
  unfold Covered
  decide

theorem ninth_miss :
    Coherent 1 1 (miss seven 3) ∧ ∀ w, Fits 1 1 (miss seven 3) w → ¬ Able w := by
  apply forced_no.mpr
  exact ⟨⟨exceptOne 3, by unfold Fits; decide⟩, by decide⟩

/-- The ninth try resolves only the work axis. -/
theorem applause_still_open (log : Log n) :
    ¬ KnowBoth a b log ⟨none, some true⟩ := by
  rw [both_iff]
  simp [SettlesVote]

/-- Once the work verdict is earned, a silent counterpart to the yes suffices. -/
theorem one_more_bit (real : Coherent a b s) (settled : ¬ Both a b s) (control : Bool) :
    KnowBoth a b s ⟨some control, some true⟩ := by
  refine (both_iff _).mpr ⟨real, ?_, by cases control <;> simp [SettlesVote]⟩
  by_cases over : a < Total s.no
  · exact Or.inl over
  refine Or.inr fun i => Nat.lt_of_not_ge fun low => ?_
  exact settled (two_worlds.mpr ⟨Nat.le_of_not_gt over,i,low⟩)

end Peaches.Encore

/-! ## Joint -/
/-! The room voted yes. Suppose we have an exact matched control available
    for one additional observation. At any point the observer may choose it
    or another work test. No ordinary interview guarantees such an oracle. -/
namespace Peaches.Joint
open Hearing Live Verdict Encore

variable {n a b k : Nat} {s : Log n}

/-- Before the control, zero moves suffice only on an unreachable branch.
    Retrieving the control reveals the pitch effect in either outcome.
    The remaining work problem is identical in both branches. -/
def Await (a b : Nat) (s : Log n) : Nat → Prop
  | 0 => ¬Coherent a b s
  | k+1 => Can a b s k ∨
      ∃ i, Await a b (pass s i) k ∧ Await a b (miss s i) k

theorem control_leaves_the_work (real : Coherent a b s) (v : Bool) :
    KnowBoth a b s ⟨some v, some true⟩ ↔ ¬ Both a b s := by
  refine ⟨?_, fun h => one_more_bit real h v⟩
  intro knows live
  obtain ⟨_, decision, _⟩ := (both_iff _).mp knows
  obtain ⟨cap,i,h⟩ := two_worlds.mp live
  exact decision.elim (Nat.not_lt.mpr cap) (fun all => Nat.not_lt.mpr h (all i))

/-- Delaying the silent control, even to a different depth on every path,
    cannot make it cheaper. -/
theorem add_one : Await a b s (k+1) ↔ Can a b s k := by
  induction k generalizing s with
  | zero =>
    rw [Await]
    refine ⟨?_,Or.inl⟩
    rintro (work | ⟨i,hp,_⟩)
    · exact work
    · rw [Can]
      intro both
      have cap := (two_worlds.mp both).1
      exact hp ⟨_,fits_all.mpr cap⟩
  | succ k ih =>
    rw [Await]
    refine ⟨?_,Or.inl⟩
    rintro (work | ⟨i,hp,hn⟩)
    · exact work
    · rw [Can]
      exact Or.inr ⟨i,(ih).mp hp,(ih).mp hn⟩

open scoped Classical

theorem exact_joint (real : Coherent a b s) :
    Await a b s k ↔ 1 + (if _ : Both a b s then remaining a b s else 0) ≤ k := by
  classical
  cases k with
  | zero =>
    rw [Await]
    simp [real]
  | succ k =>
    rw [add_one, cost_iff]
    by_cases live : Both a b s
    · simp [live]
      omega
    · simp [live]

theorem clean_start (hn : 0 < n) :
    Await a b (empty n) k ↔ n * (b+1) + a + 1 ≤ k := by
  cases k with
  | zero =>
    have real : Coherent a b (empty n) := ⟨_,fits_all.mpr (by simp [empty,total_const])⟩
    simp [Await,real]
  | succ k => rw [add_one, start_iff hn, Nat.succ_le_succ_iff]

theorem last_two : Await 1 1 seven k ↔ 2 ≤ k := by
  have real : Coherent 1 1 seven := ⟨_, fits_all.mpr (by decide)⟩
  rw [exact_joint real, dite_eq_left split_seven]
  rfl

end Peaches.Joint
