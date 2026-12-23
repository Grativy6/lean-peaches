import Std

/-!
# The Last No
A Lean PEACHES experiment · Christopher D. Pang with Hearthline

A page is one observation at a fixed resolution. The candidate class and
shelf policy are fixed before the observations. Evidence is truthful.
The main tests allow arbitrary dependencies between pages and arbitrary
shelf labels. Later examples give sharper results under extra conditions.
-/

namespace EarnedShelf

namespace Learning

variable {B : Type}

def Refines (after before : B → Prop) : Prop :=
  ∀ b, after b → before b

def Open (v : B → Prop) : Prop := ∃ b, v b

def RulesOut (v against : B → Prop) : Prop :=
  ∀ b, v b → ¬ against b

/-- An inconsistent record never certifies a fact. -/
def Knows (v fact : B → Prop) : Prop := Open v ∧ ∀ b, v b → fact b

def Learns (before after : B → Prop) : Prop :=
  ∃ fact, Knows after fact ∧ ¬ Knows before fact

theorem fact_iff_no_counterexample {v : B → Prop} (ok : Open v) (fact : B → Prop) :
    Knows v fact ↔ RulesOut v (fun b => ¬ fact b) := by
  constructor
  · exact fun h b hb no => no (h.2 b hb)
  · exact fun h => ⟨ok, fun b hb => Classical.byContradiction (h b hb)⟩

theorem retains {v w fact : B → Prop} (step : Refines w v) (ok : Open w)
    (h : Knows v fact) : Knows w fact :=
  ⟨ok, fun b hb => h.2 b (step b hb)⟩

/-- With a live refinement, a fact is newly certain exactly when its
    counterexamples used to be possible and have all been excluded. -/
theorem new_fact_iff {v w : B → Prop} (step : Refines w v) (ok : Open w)
    (fact : B → Prop) :
    Knows w fact ∧ ¬ Knows v fact ↔
      (∃ b, v b ∧ ¬ fact b) ∧ RulesOut w (fun b => ¬ fact b) := by
  obtain ⟨a, ha⟩ := ok
  have vk : Open v := ⟨a, step a ha⟩
  rw [fact_iff_no_counterexample ⟨a, ha⟩, fact_iff_no_counterexample vk]
  constructor
  · rintro ⟨hw, hv⟩
    refine ⟨Classical.byContradiction ?_, hw⟩
    exact fun none => hv fun b hb h => none ⟨b,hb,h⟩
  · rintro ⟨⟨b,hb,bad⟩, hw⟩
    exact ⟨hw, fun hv => hv b hb bad⟩

/-- All predicates can be asked about. Smaller vocabularies may fail
    to distinguish a removed book from a surviving one. -/
theorem learns_iff_excludes {v w : B → Prop} (step : Refines w v) (ok : Open w) :
    Learns v w ↔ ∃ b, v b ∧ ¬ w b := by
  constructor
  · rintro ⟨fact, hw, old⟩
    obtain ⟨b,hb,bad⟩ := ((new_fact_iff step ok fact).mp ⟨hw,old⟩).1
    exact ⟨b,hb,fun h => bad (hw.2 b h)⟩
  · rintro ⟨b,hb,gone⟩
    exact ⟨fun c => c ≠ b, ⟨ok, fun c hc e => gone (e ▸ hc)⟩,
      fun h => h.2 b hb rfl⟩

/-- Only questions about a chosen meaning, possibly much coarser than a book. -/
def Possible {S : Type} (meaning : B → S) (v : B → Prop) (s : S) : Prop :=
  ∃ b, v b ∧ meaning b = s

def LearnsAbout {S : Type} (meaning : B → S) (v w : B → Prop) : Prop :=
  ∃ f : S → Prop, Knows w (fun b => f (meaning b)) ∧ ¬ Knows v (fun b => f (meaning b))

theorem learns_about_iff {S : Type} (meaning : B → S) {v w : B → Prop}
    (step : Refines w v) (ok : Open w) :
    LearnsAbout meaning v w ↔ ∃ s, Possible meaning v s ∧ ¬ Possible meaning w s := by
  constructor
  · rintro ⟨f,new,old⟩
    obtain ⟨b,hb,bad⟩ := ((new_fact_iff step ok _).mp ⟨new,old⟩).1
    refine ⟨meaning b, ⟨b,hb,rfl⟩, ?_⟩
    rintro ⟨c,hc,eq⟩
    exact bad (eq ▸ new.2 c hc)
  · rintro ⟨s,⟨b,hb,e⟩,gone⟩
    exact ⟨fun t => t ≠ s, ⟨ok, fun c hc eq => gone ⟨c,hc,eq⟩⟩,
      fun h => h.2 b hb e⟩

/-- Exact criterion for a test on live records to mean exclusion of
    ONE fixed forbidden class. Refining successful records must preserve
    success. Pooling any family of successful records must also preserve it.
    Coverage formulates pooling without a universe restriction. -/
def Downward (test : (B → Prop) → Prop) : Prop :=
  ∀ v w, Open w → Refines w v → test v → test w

def Pools (test : (B → Prop) → Prop) : Prop :=
  ∀ v, Open v → (∀ b, v b → ∃ w, w b ∧ Refines w v ∧ test w) → test v

theorem one_exclusion_iff (test : (B → Prop) → Prop) :
    (∃ bad, ∀ v, Open v → (test v ↔ RulesOut v bad)) ↔ Downward test ∧ Pools test := by
  constructor
  · rintro ⟨bad,h⟩
    constructor
    · intro v w hw step yes
      obtain ⟨a,ha⟩ := hw
      exact (h w ⟨a,ha⟩).mpr fun b hb =>
        (h v ⟨a,step a ha⟩).mp yes b (step b hb)
    · intro v hv cover
      refine (h v hv).mpr ?_
      intro b hb
      obtain ⟨w,wb,_,yes⟩ := cover b hb
      exact (h w ⟨b,wb⟩).mp yes b wb
  · rintro ⟨down,pool⟩
    refine ⟨fun b => ¬ test (fun x => x = b), ?_⟩
    intro v hv
    constructor
    · intro yes b hb no
      exact no (down v (fun x => x = b) ⟨b,rfl⟩ (fun x eq => eq.symm ▸ hb) yes)
    · intro none
      apply pool v hv
      intro b hb
      exact ⟨fun x => x = b, rfl, fun x eq => eq.symm ▸ hb,
        Classical.byContradiction (none b hb)⟩

variable {S : Type}

/-- The record forces an answer, without specifying which answer in advance. -/
def Settled (meaning : B → S) (v : B → Prop) : Prop :=
  ∃ s, Knows v (fun b => meaning b = s)

def Both (v : B → Prop) (p : B × B) : Prop := v p.1 ∧ v p.2

/-- Singleton records always settle the question. If two books can give
    different answers, no single fixed class of forbidden books works
    on every live record. -/
theorem settled_has_no_single_exclusion (meaning : B → S) {x y : B}
    (diff : meaning x ≠ meaning y) :
    ¬ ∃ bad, ∀ v, Open v → (Settled meaning v ↔ RulesOut v bad) := by
  intro h
  have pool := ((one_exclusion_iff _).mp h).2
  have result := pool (fun _ => True) ⟨x,trivial⟩ (by
    intro b _
    exact ⟨fun u => u = b, rfl, fun _ _ => trivial, meaning b,
      ⟨b,rfl⟩, fun _ he => congrArg meaning he⟩)
  obtain ⟨s,hs⟩ := result
  exact diff ((hs.2 x trivial).trans (hs.2 y trivial).symm)

/-- Moving up one level suffices. The last possible disagreement must go. -/
theorem settled_iff_no_pair (meaning : B → S) {v : B → Prop} (live : Open v) :
    Settled meaning v ↔ RulesOut (Both v) (fun p => meaning p.1 ≠ meaning p.2) := by
  constructor
  · rintro ⟨s,h⟩ ⟨x,y⟩ ⟨hx,hy⟩ diff
    exact diff ((h.2 x hx).trans (h.2 y hy).symm)
  · intro no
    obtain ⟨x,hx⟩ := live
    exact ⟨meaning x, ⟨x,hx⟩,
      fun b hb => Classical.byContradiction (no (b,x) ⟨hb,hx⟩)⟩

/-- Classify ALL pair tests. For each disagreeing pair, at least one
    orientation must be marked. No agreeing pair can be marked. -/
theorem all_pair_tests (meaning : B → S) (bad : B × B → Prop) :
    (∀ v, Open v → (Settled meaning v ↔ RulesOut (Both v) bad)) ↔
      ∀ x y, (bad (x,y) ∨ bad (y,x)) ↔ meaning x ≠ meaning y := by
  classical
  constructor
  · intro works
    have safe (x y : B) (same : meaning x = meaning y) : ¬ bad (x,y) := by
      let v := fun b => b = x ∨ b = y
      have ok : Open v := ⟨x,.inl rfl⟩
      have settles : Settled meaning v := by
        refine ⟨meaning y, ok, ?_⟩
        rintro b (rfl|rfl)
        · exact same
        · rfl
      exact (works v ok).mp settles (x,y) ⟨.inl rfl,.inr rfl⟩
    intro x y
    constructor
    · intro h same
      exact h.elim (safe x y same) (safe y x same.symm)
    · intro ne
      apply Classical.byContradiction
      intro miss
      let v := fun b => b = x ∨ b = y
      have ok : Open v := ⟨x,.inl rfl⟩
      have none : RulesOut (Both v) bad := by
        rintro ⟨a,b⟩ ⟨ha,hb⟩
        change (a = x ∨ a = y) at ha
        change (b = x ∨ b = y) at hb
        rcases ha with h|h <;> rcases hb with g|g <;> subst a <;> subst b
        · exact safe x x rfl
        · exact fun badXY => miss (.inl badXY)
        · exact fun badYX => miss (.inr badYX)
        · exact safe y y rfl
      obtain ⟨s,hs⟩ := (works v ok).mpr none
      exact ne ((hs.2 x (.inl rfl)).trans (hs.2 y (.inr rfl)).symm)
  · intro exactPairs v ok
    rw [settled_iff_no_pair meaning ok]
    constructor
    · rintro no ⟨x,y⟩ both xy
      exact no (x,y) both ((exactPairs x y).mp (.inl xy))
    · rintro no ⟨x,y⟩ both diff
      exact ((exactPairs x y).mpr diff).elim (no (x,y) both) (no (y,x) both.symm)

end Learning

namespace Placement

open Learning

variable {B S : Type} {v : B → Prop} {fits : B → S → Prop}

def Covered (v : B → Prop) (fits : B → S → Prop) : Prop :=
  ∀ b, v b → ∃ s, fits b s

def Exclusive (v : B → Prop) (fits : B → S → Prop) : Prop :=
  ∀ b, v b → ∀ s t, fits b s → fits b t → s = t

def NoRivals (v : B → Prop) (fits : B → S → Prop) (s : S) : Prop :=
  ∀ t, t ≠ s → RulesOut v (fun b => fits b t)

/-- Coverage buys the forward inference. Uniqueness buys the converse. -/
theorem last_shelf {s : S} (live : Open v) (cover : Covered v fits)
    (no : NoRivals v fits s) : Knows v (fun b => fits b s) := by
  refine ⟨live, ?_⟩
  intro b hb
  obtain ⟨t,ht⟩ := cover b hb
  have eq : t = s := Classical.byContradiction (fun ne => no t ne b hb ht)
  exact eq ▸ ht

theorem excludes_rivals {s : S} (unique : Exclusive v fits)
    (yes : Knows v (fun b => fits b s)) : NoRivals v fits s :=
  fun t ne b hb ht => ne (unique b hb t s ht (yes.2 b hb))

theorem partition_iff (live : Open v) (cover : Covered v fits)
    (unique : Exclusive v fits) (s : S) :
    Knows v (fun b => fits b s) ↔ NoRivals v fits s :=
  ⟨excludes_rivals unique, last_shelf live cover⟩

/-- Even a surviving candidate for s plus exclusion of all its rivals
    can fail when some admissible book has no home. -/
theorem gap :
    let f := fun b s : Bool => b = true ∧ s = true
    let all := fun _ : Bool => True
    Open all ∧ Exclusive all f ∧ (∃ b, all b ∧ f b true) ∧
      NoRivals all f true ∧ ¬ Knows all (fun b => f b true) := by
  exact ⟨⟨true,trivial⟩, fun _ _ _ _ x y => x.2.trans y.2.symm,
    ⟨true,trivial,rfl,rfl⟩, fun _ ne _ _ h => ne h.2, fun h => Bool.false_ne_true (h.2 false trivial).1⟩

theorem overlap :
    let f := fun (_ : Unit) (_ : Bool) => True
    let all := fun _ : Unit => True
    Covered all f ∧ Knows all (fun b => f b true) ∧ ¬ NoRivals all f true := by
  exact ⟨fun _ _ => ⟨true,trivial⟩, ⟨⟨(),trivial⟩,fun _ _ => trivial⟩,
    fun no => no false Bool.false_ne_true () trivial trivial⟩

theorem contradiction (s : S) (fits : B → S → Prop) :
    NoRivals (fun _ => False) fits s ∧ ¬ Knows (fun _ => False) (fun b => fits b s) := by
  exact ⟨fun _ _ _ impossible => impossible.elim,
    fun h => h.1.elim (fun _ impossible => impossible)⟩

end Placement

namespace Reading

open Learning

variable {B I V S : Type}

/-- B can include context outside the text. Two worlds may have the same
    page observations. The shelf policy and permitted worlds are fixed. -/
def Match (page : B → I → V) (seen : I → Prop) (a b : B) : Prop :=
  ∀ i, seen i → page a i = page b i

def Live (allowed : B → Prop) (page : B → I → V) (a : B) (seen : I → Prop) : B → Prop :=
  fun b => allowed b ∧ Match page seen a b

def Earns (allowed : B → Prop) (page : B → I → V) (home : B → S)
    (a : B) (seen : I → Prop) : Prop :=
  Knows (Live allowed page a seen) (fun b => home b = home a)

variable {allowed : B → Prop} {page : B → I → V} {home : B → S}
    {a : B} {seen : I → Prop}

theorem actual_survives (ha : allowed a) :
    Live allowed page a seen a := ⟨ha, fun _ _ => rfl⟩

theorem read_more {more : I → Prop} (inc : ∀ i, seen i → more i) :
    Refines (Live allowed page a more) (Live allowed page a seen) :=
  fun _ hb => ⟨hb.1, fun i hi => hb.2 i (inc i hi)⟩

/-- Exact stopping criterion with no independence assumption. The observed
    pages must intersect the differences from every wrong-shelf book. -/
theorem hit_every_rival (ha : allowed a) :
    Earns allowed page home a seen ↔
    ∀ b, allowed b → home b ≠ home a → ∃ i, seen i ∧ page a i ≠ page b i := by
  constructor
  · intro earned b hb wrong
    apply Classical.byContradiction
    intro miss
    exact wrong (earned.2 b ⟨hb, fun i hi =>
      Classical.byContradiction (fun ne => miss ⟨i,hi,ne⟩)⟩)
  · intro hit
    refine ⟨⟨a,actual_survives ha⟩, ?_⟩
    intro b hb
    apply Classical.byContradiction
    intro wrong
    obtain ⟨i,hi,diff⟩ := hit b hb.1 wrong
    exact diff (hb.2 i hi)

/-- The exact price is the minimum size of a set of pages hitting all
    wrong-shelf differences. This equivalence also handles impossible budgets. -/
theorem budget_iff (ha : allowed a) (n : Nat) :
    (∃ l : List I, l.length ≤ n ∧ Earns allowed page home a (fun i => i ∈ l)) ↔
    ∃ l : List I, l.length ≤ n ∧
      ∀ b, allowed b → home b ≠ home a → ∃ i ∈ l, page a i ≠ page b i := by
  exact exists_congr fun _ => and_congr_right fun _ => hit_every_rival ha

def TextDecides (allowed : B → Prop) (page : B → I → V) (home : B → S) : Prop :=
  ∀ a b, allowed a → allowed b → (∀ i, page a i = page b i) → home b = home a

theorem whole_suffices_iff :
    (∀ a, allowed a → Earns allowed page home a (fun _ => True)) ↔
    TextDecides allowed page home := by
  constructor
  · intro all x y hx hy eq
    exact (all x hx).2 y ⟨hy,fun i _ => eq i⟩
  · intro h x hx
    exact ⟨⟨x,actual_survives hx⟩, fun y hy => h x y hx hy.1 (fun i => hy.2 i trivial)⟩

/-- Similarity to other books can depend on an unread neighbour.
    This fixed example has only one visible page and a hidden second bit. -/
theorem unseen_neighbour :
    ¬ TextDecides (fun _ : Bool × Bool => True)
      (fun b (_ : Unit) => b.1) (fun b => b.1 == b.2) := by
  intro h
  exact Bool.false_ne_true (h (true,true) (true,false) trivial trivial (fun _ => rfl))

/-- A particular book can need every page. Each page then has its own
    rival that agrees everywhere else. This is a per-book test. -/
def NeedsAll (allowed : B → Prop) (page : B → I → V) (home : B → S) (a : B) : Prop :=
  ∀ seen, Earns allowed page home a seen → ∀ i, seen i

theorem needs_all_iff (ha : allowed a) (enough : TextDecides allowed page home) :
    NeedsAll allowed page home a ↔
    ∀ i, ∃ b, allowed b ∧ home b ≠ home a ∧ page a i ≠ page b i ∧
      ∀ j, j ≠ i → page a j = page b j := by
  constructor
  · intro all i
    apply Classical.byContradiction
    intro no
    have earn : Earns allowed page home a (fun j => j ≠ i) := by
      refine ⟨⟨a,actual_survives ha⟩, ?_⟩
      intro b hb
      apply Classical.byContradiction
      intro wrong
      refine no ⟨b,hb.1,wrong,?_,hb.2⟩
      intro eq
      exact wrong (enough a b ha hb.1 (fun j => by
        by_cases e : j = i
        · exact e.symm ▸ eq
        · exact hb.2 j e))
    exact all _ earn i rfl
  · intro rivals view earned i
    obtain ⟨b,hb,wrong,_,rest⟩ := rivals i
    obtain ⟨j,hj,diff⟩ := (hit_every_rival ha).mp earned b hb wrong
    have e : j = i := Classical.byContradiction (fun ne => diff (rest j ne))
    exact e ▸ hj

/-- A fixed subset chosen before the book is seen has a different
    quantifier order. Each page may have a different pair of witnesses. -/
theorem fixed_plan_iff (enough : TextDecides allowed page home) :
    (∀ plan, (∀ a, allowed a → Earns allowed page home a plan) → ∀ i, plan i) ↔
    ∀ i, ∃ a b, allowed a ∧ allowed b ∧ home b ≠ home a ∧ page a i ≠ page b i ∧
      ∀ j, j ≠ i → page a j = page b j := by
  constructor
  · intro force i
    apply Classical.byContradiction
    intro no
    apply force (fun j => j ≠ i) _ i rfl
    intro x hx
    refine ⟨⟨x,actual_survives hx⟩, ?_⟩
    intro y hy
    apply Classical.byContradiction
    intro wrong
    refine no ⟨x,y,hx,hy.1,wrong,?_,hy.2⟩
    intro eq
    apply wrong
    apply enough x y hx hy.1
    intro j
    by_cases e : j = i
    · exact e.symm ▸ eq
    · exact hy.2 j e
  · intro rivals plan win i
    obtain ⟨x,y,hx,hy,wrong,_,rest⟩ := rivals i
    obtain ⟨j,hj,diff⟩ := (hit_every_rival hx).mp (win x hx) y hy wrong
    have e : j = i := Classical.byContradiction (fun ne => diff (rest j ne))
    exact e ▸ hj

end Reading

end EarnedShelf

/-!
A fixed threshold for two shelves. Page labels are distinct natural numbers.
Each page carries one of two votes. Every filling of the pages is allowed.
A reader may make arbitrary adaptive queries, even reread or ask outside the book.
Its cost counts calls on a real book, not the height of an unreachable branch.
-/
namespace EarnedShelf.Majority

abbrev Book := Nat → Bool

def hits (pages : List Nat) (b : Book) : Nat := (pages.filter b).length

def shelf (pages : List Nat) (quota : Nat) (b : Book) : Bool :=
  decide (quota ≤ hits pages b)

inductive Tree where
  | leaf (answer : Bool)
  | ask (page : Nat) (next : Bool → Tree)

noncomputable def Tree.answer : Tree → Book → Bool
  | .leaf a, _ => a
  | .ask i next, b => (next (b i)).answer b

noncomputable def Tree.calls : Tree → Book → Nat
  | .leaf _, _ => 0
  | .ask i next, b => (next (b i)).calls b + 1

noncomputable def Tree.visits : Tree → Book → List Nat
  | .leaf _, _ => []
  | .ask i next, b => i :: (next (b i)).visits b

def Solves (t : Tree) (pages : List Nat) (quota : Nat) : Prop :=
  ∀ b, t.answer b = shelf pages quota b

def WithinBudget (t : Tree) (budget : Nat) : Prop :=
  ∀ b, t.calls b ≤ budget

/-- Query the listed pages, subtracting a vote from the quota whenever it arrives. -/
noncomputable def scan : List Nat → Nat → Tree
  | [], q => .leaf (decide (q = 0))
  | i :: rest, q => .ask i (fun v => scan rest (q - v.toNat))

theorem scan_correct (r : List Nat) (q : Nat) : Solves (scan r q) r q := by
  intro b
  induction r generalizing q with
  | nil => simp [Tree.answer, scan, shelf, hits]
  | cons i r ih =>
    rw [scan, Tree.answer, ih]
    unfold shelf hits
    cases h : b i <;> simp [h] <;> omega

theorem scan_calls (r : List Nat) (q : Nat) (b : Book) :
    (scan r q).calls b = r.length := by
  induction r generalizing q with
  | nil => rfl
  | cons i r ih => rw [scan, Tree.calls, ih, List.length_cons]

/-- Pages outside the free list have the values fixed by the earlier queries. -/
def Extends (r : List Nat) (fixed b : Book) : Prop :=
  ∀ i, i ∉ r → b i = fixed i

private theorem next_free {r : List Nat} {fixed b : Book} {i : Nat} {v : Bool}
    (hi : i ∈ r) (free : Extends (r.erase i) (fun j => if j = i then v else fixed j) b) :
    Extends r fixed b := by
  intro j hj
  have ne : j ≠ i := by rintro rfl; exact hj hi
  simpa [ne] using free j (fun h => hj (List.mem_of_mem_erase h))

private theorem forced {r : List Nat} {fixed b : Book} {i : Nat} {v : Bool}
    (nd : r.Nodup) (free : Extends (r.erase i) (fun j => if j = i then v else fixed j) b) :
    b i = v := by
  simpa using free i nd.not_mem_erase

private theorem after_vote {r : List Nat} {i : Nat} (hi : i ∈ r) (q : Nat) (b : Book) :
    shelf r q b = shelf (r.erase i) (q - (b i).toNat) b := by
  unfold shelf hits
  rw [((List.perm_cons_erase hi).filter b).length_eq]
  cases h : b i <;> simp [h] <;> omega

/-- A nonconstant quota can be kept undecided until the last free page.
If the quota is still two or more, answer yes. Otherwise answer no.
A repeated or irrelevant query consumes a call without changing the problem. -/
theorem force_all (t : Tree) (r : List Nat) (q : Nat) (fixed : Book)
    (nd : r.Nodup) (pos : 0 < q) (cap : q ≤ r.length)
    (ok : ∀ b, Extends r fixed b → t.answer b = shelf r q b) :
    ∃ b, Extends r fixed b ∧ r.length ≤ t.calls b ∧ r ⊆ t.visits b := by
  induction t generalizing r q fixed with
  | leaf a =>
    let fill := fun (v : Bool) (j : Nat) => if j ∈ r then v else fixed j
    have uniform (v : Bool) : Extends r fixed (fill v) := by
      intro j hj
      simp [fill, hj]
    have low := ok _ (uniform false)
    have high := ok _ (uniform true)
    have lf : r.filter (fill false) = [] := List.filter_eq_nil_iff.mpr
      (fun j hj => by simp [fill, hj])
    have hf : r.filter (fill true) = r := List.filter_eq_self.mpr
      (fun j hj => by simp [fill, hj])
    simp [Tree.answer, shelf, hits, lf, hf, cap, Nat.ne_of_gt pos] at low high
    simp [low] at high
  | ask i next ih =>
    by_cases hi : i ∈ r
    · by_cases tiny : r.length ≤ 1
      · refine ⟨fixed, fun _ _ => rfl, by rw [Tree.calls]; omega, ?_⟩
        have empty : r.erase i = [] := List.eq_nil_of_length_eq_zero
          (by rw [List.length_erase_of_mem hi]; omega)
        intro j hj
        have only := (List.perm_cons_erase hi).mem_iff.mp hj
        simp [empty] at only
        rw [Tree.visits]
        exact List.mem_cons.mpr (.inl only)
      let v := decide (1 < q)
      let f : Book := fun j => if j = i then v else fixed j
      have step : 0 < q - v.toNat ∧ q - v.toNat ≤ (r.erase i).length := by
        rw [List.length_erase_of_mem hi]
        by_cases many : 1 < q <;> simp [v, many] <;> omega
      have restricted : ∀ b, Extends (r.erase i) f b →
          (next v).answer b = shelf (r.erase i) (q - v.toNat) b := by
        intro b free
        have ans := ok b (next_free hi free)
        rw [Tree.answer, after_vote hi, forced nd free] at ans
        exact ans
      obtain ⟨b, free, cost, allPages⟩ := ih v _ _ f (nd.erase i) step.1 step.2 restricted
      refine ⟨b, next_free hi free, ?_, ?_⟩
      · rw [Tree.calls, forced nd free]
        rw [List.length_erase_of_mem hi] at cost
        omega
      · rw [Tree.visits, forced nd free]
        intro j hj
        exact List.mem_cons.mpr ((List.mem_cons.mp
          ((List.perm_cons_erase hi).mem_iff.mp hj)).imp_right (fun h => allPages h))
    · have same : ∀ b, Extends r fixed b → (next (fixed i)).answer b = shelf r q b := by
        intro b free
        simpa only [Tree.answer, free i hi] using ok b free
      obtain ⟨b, free, cost, allPages⟩ := ih (fixed i) r q fixed nd pos cap same
      refine ⟨b, free, ?_, ?_⟩
      · rw [Tree.calls, free i hi]
        omega
      · rw [Tree.visits, free i hi]
        exact fun _ h => List.mem_cons.mpr (.inr (allPages h))

/-- For every exact reader there is one actual book on which it queries every
    listed page, no matter how the next page depends on previous answers. -/
theorem worst_case {r : List Nat} {q : Nat} {t : Tree} (nd : r.Nodup)
    (pos : 0 < q) (cap : q ≤ r.length) (ok : Solves t r q) :
    ∃ b, r.length ≤ t.calls b ∧ r ⊆ t.visits b := by
  obtain ⟨b, _, cost, allPages⟩ :=
    force_all t r q (fun _ => false) nd pos cap (fun b _ => ok b)
  exact ⟨b, cost, allPages⟩

theorem budget_iff {r : List Nat} {q budget : Nat} (nd : r.Nodup)
    (pos : 0 < q) (cap : q ≤ r.length) :
    (∃ t, Solves t r q ∧ WithinBudget t budget) ↔ r.length ≤ budget := by
  constructor
  · rintro ⟨t, ok, bound⟩
    obtain ⟨b, cost, _⟩ := worst_case nd pos cap ok
    exact Nat.le_trans cost (bound b)
  · exact fun enough =>
      ⟨scan r q, scan_correct _ _, fun b => by rw [scan_calls]; exact enough⟩

theorem majority_budget (k budget : Nat) :
    (∃ t, Solves t (List.range (2*k+1)) (k+1) ∧ WithinBudget t budget) ↔
    2*k+1 ≤ budget := by
  rw [budget_iff List.nodup_range (by omega) (by rw [List.length_range]; omega),
      List.length_range]

/-- Seen labels form a sublist of pages in page-number order. Query order
    is irrelevant once the observations have been made. -/
def Certificate (pages : List Nat) (quota : Nat) (b : Book) (seen : List Nat) : Prop :=
  ∀ c : Book, (∀ i, i ∈ seen → c i = b i) → shelf pages quota c = shelf pages quota b

def opposite (b : Book) : Book := fun i => !(b i)

theorem split_count (r : List Nat) (b : Book) :
    hits r b + hits r (opposite b) = r.length := by
  unfold hits opposite
  simpa only [List.length_append] using (List.filter_append_perm b r).length_eq

private theorem only_seen {r s : List Nat} (sub : s.Sublist r) (nd : r.Nodup)
    {b : Book} (rest : ∀ j, j ∈ r → j ∉ s → b j = false) :
    hits r b = hits s b := by
  induction sub with
  | slnil => rfl
  | @cons u v a sub ih =>
    obtain ⟨new, tail⟩ := List.nodup_cons.mp nd
    have no : b a = false := rest a (by simp) (fun h => new (sub.subset h))
    have eq := ih tail (fun j hj => rest j (by simp [hj]))
    simpa [hits, no] using eq
  | @cons_cons u v a sub ih =>
    obtain ⟨new, tail⟩ := List.nodup_cons.mp nd
    have eq := ih tail (fun j hj out => rest j (by simp [hj]) (by
      intro h
      rcases List.mem_cons.mp h with e | h
      · exact new (e ▸ hj)
      · exact out h))
    unfold hits at *
    cases h : b a <;> simp [h, eq]

private theorem extension_bound {r s : List Nat} (sub : s.Sublist r)
    {b c : Book} (agree : ∀ i, i ∈ s → c i = b i) :
    hits s b ≤ hits r c := by
  unfold hits
  rw [← List.filter_congr agree]
  exact (sub.filter c).length_le

/-- Exact stopping rule. Either enough yes votes are already visible or
    enough no votes are visible to make the quota impossible. -/
theorem certificate_iff {r s : List Nat} {q : Nat} {b : Book}
    (nd : r.Nodup) (sub : s.Sublist r) :
    Certificate r q b s ↔ q ≤ hits s b ∨ r.length < q + hits s (opposite b) := by
  constructor
  · intro cert
    let fill := fun (v : Bool) (i : Nat) => if i ∈ s then b i else v
    have agrees (v : Bool) : ∀ i, i ∈ s → fill v i = b i :=
      fun i hi => by simp [fill, hi]
    have eq := (cert _ (agrees false)).trans (cert _ (agrees true)).symm
    have low : hits r (fill false) = hits s b := by
      rw [only_seen sub nd (b := fill false) (fun j _ hj => by simp [fill, hj])]
      exact congrArg List.length (List.filter_congr (agrees false))
    have high : hits r (opposite (fill true)) = hits s (opposite b) := by
      rw [only_seen sub nd (b := opposite (fill true))
        (fun j _ hj => by simp [opposite, fill, hj])]
      exact congrArg List.length (List.filter_congr
        (fun i hi => congrArg Bool.not (agrees true i hi)))
    have sum := split_count r (fill true)
    unfold shelf at eq
    simp only [decide_eq_decide] at eq
    omega
  · intro enough c agree
    have bound₁ := extension_bound sub agree
    have bound₂ := extension_bound sub (b := opposite b) (c := opposite c)
      (fun i hi => congrArg Bool.not (agree i hi))
    have bound₃ := extension_bound sub (b := b) (c := b) (fun _ _ => rfl)
    have bound₄ := extension_bound sub (b := opposite b) (c := opposite b) (fun _ _ => rfl)
    have bs := split_count r b
    have cs := split_count r c
    unfold shelf
    simp only [decide_eq_decide]
    omega

private theorem choose_votes {r : List Nat} {b : Book} {n : Nat} (plenty : n ≤ hits r b) :
    ∃ s, s.Sublist r ∧ s.length = n ∧ hits s b = n := by
  let s := (r.filter b).take n
  have len : s.length = n := (List.length_take).trans (Nat.min_eq_left plenty)
  have allYes : s.filter b = s := List.filter_eq_self.mpr (fun i hi =>
    (List.mem_filter.mp (List.mem_of_mem_take hi)).2)
  exact ⟨s, (List.take_sublist n _).trans List.filter_sublist, len, by rw [hits, allYes, len]⟩

/-- On *each* particular book, a smallest majority certificate has exactly
    k+1 pages. No claim that a reader knows those pages in advance. -/
theorem majority_certificate {r : List Nat} (nd : r.Nodup) (k : Nat) (size : r.length = 2*k+1)
    (b : Book) (budget : Nat) :
    (∃ s, s.Sublist r ∧ s.length ≤ budget ∧ Certificate r (k+1) b s) ↔ k+1 ≤ budget := by
  constructor
  · rintro ⟨s, sub, small, cert⟩
    have := (certificate_iff nd sub).mp cert
    have split := split_count s b
    omega
  · intro enough
    have split := split_count r b
    by_cases yes : k+1 ≤ hits r b
    · obtain ⟨s, sub, len, count⟩ := choose_votes yes
      exact ⟨s, sub, by omega, (certificate_iff nd sub).mpr (.inl (by omega))⟩
    · have no : k+1 ≤ hits r (opposite b) := by omega
      obtain ⟨s, sub, len, count⟩ := choose_votes no
      exact ⟨s, sub, by omega, (certificate_iff nd sub).mpr (.inr (by omega))⟩

end EarnedShelf.Majority

namespace EarnedShelf.Majority

/-- The stopping test used for vote counting is the general evidence
    criterion instantiated on the fixed quota policy. -/
theorem earns_certificate (r s : List Nat) (q : Nat) (a : Book) :
    Reading.Earns (fun _ => True) (fun b : Book => b) (shelf r q) a
      (fun i => i ∈ s) ↔ Certificate r q a s := by
  constructor
  · intro h c same
    exact h.2 c ⟨trivial, fun i hi => (same i hi).symm⟩
  · intro h
    exact ⟨⟨a, Reading.actual_survives trivial⟩, fun c hc => h c (fun i hi => (hc.2 i hi).symm)⟩

end EarnedShelf.Majority

namespace EarnedShelf.Scores

/-! Each page has two possible readings. Contributions can be arbitrary
integers. Unknown pages vary independently. A fixed table of contributions
lets a score represent the difference between two shelf affinities.
The proofs allow a different most challenging completion for each rival. -/

open Learning

abbrev Book (I : Type) := I → Bool
abbrev Points (I : Type) := I → Bool → Int

variable {I S : Type}

def Agrees (seen : I → Prop) (a b : Book I) : Prop :=
  ∀ i, seen i → b i = a i

noncomputable def score (p : Points I) (b : Book I) : List I → Int
  | [] => 0
  | i :: r => p i (b i) + score p b r

/-- Pick the least or greatest local score on every unknown page. -/
noncomputable def low (p : Points I) (seen : I → Prop) (a : Book I) : Book I := by
  classical
  exact fun i => if seen i then a i else decide (p i true ≤ p i false)

noncomputable def high (p : Points I) (seen : I → Prop) (a : Book I) : Book I := by
  classical
  exact fun i => if seen i then a i else decide (p i false ≤ p i true)

variable (p : Points I) (seen : I → Prop) (a : Book I) (r : List I)

theorem low_allowed : Agrees seen a (low p seen a) := by
  intro i hi
  simp [low,hi]

theorem high_allowed : Agrees seen a (high p seen a) := by
  intro i hi
  simp [high,hi]

theorem limits {b : Book I} (ok : Agrees seen a b) :
    score p (low p seen a) r ≤ score p b r ∧
    score p b r ≤ score p (high p seen a) r := by
  induction r with
  | nil => simp [score]
  | cons i r ih =>
    have bound : p i (low p seen a i) ≤ p i (b i) ∧ p i (b i) ≤ p i (high p seen a i) := by
      by_cases h : seen i
      · simp [ok i h,low,high,h]
      · by_cases u : p i true ≤ p i false <;> by_cases v : p i false ≤ p i true <;>
          cases hb : b i <;> simp [low,high,h,u,v] <;> omega
    rw [score, score, score]
    omega

theorem above_iff (cut : Int) :
    Knows (Agrees seen a) (fun b => cut ≤ score p b r) ↔
    cut ≤ score p (low p seen a) r := by
  constructor
  · exact fun h => h.2 _ (low_allowed p seen a)
  · exact fun h => ⟨⟨a,fun _ _ => rfl⟩,fun _ ok => Int.le_trans h (limits p seen a r ok).1⟩

theorem below_iff (cut : Int) :
    Knows (Agrees seen a) (fun b => score p b r < cut) ↔
    score p (high p seen a) r < cut := by
  constructor
  · exact fun h => h.2 _ (high_allowed p seen a)
  · exact fun h => ⟨⟨a,fun _ _ => rfl⟩,fun _ ok => Int.lt_of_le_of_lt (limits p seen a r ok).2 h⟩

theorem two_completions_iff (cut : Int) :
    (∃ b c, Agrees seen a b ∧ Agrees seen a c ∧ score p b r < cut ∧ cut ≤ score p c r) ↔
    score p (low p seen a) r < cut ∧ cut ≤ score p (high p seen a) r := by
  constructor
  · rintro ⟨b,c,hb,hc,no,yes⟩
    exact ⟨Int.lt_of_le_of_lt (limits p seen a r hb).1 no,
      Int.le_trans yes (limits p seen a r hc).2⟩
  · rintro ⟨no,yes⟩
    exact ⟨_,_,low_allowed p seen a, high_allowed p seen a, no, yes⟩

def edge (affinity : S → Points I) (s t : S) : Points I :=
  fun i v => affinity s i v - affinity t i v

theorem edge_score (f : S → Points I) (s t : S) (b : Book I) :
    score (edge f s t) b r = score (f s) b r - score (f t) b r := by
  induction r with
  | nil => simp [score]
  | cons i r ih =>
    rw [score, score, score, ih]
    unfold edge
    omega

/-- For ordinary top score use margin zero to accept a tie, one to
    require a strict win. The owner fixes the tie policy before reading. -/
theorem wins_iff (f : S → Points I) (s : S) (margin : S → Int) :
    Knows (Agrees seen a) (fun b => ∀ t, t ≠ s →
      score (f t) b r + margin t ≤ score (f s) b r) ↔
    ∀ t, t ≠ s → margin t ≤ score (edge f s t) (low (edge f s t) seen a) r := by
  constructor
  · intro win t other
    apply (above_iff (edge f s t) seen a r (margin t)).mp
    refine ⟨win.1, fun b ok => ?_⟩
    simp only [edge_score]
    have : score (f t) b r + margin t ≤ score (f s) b r := win.2 b ok t other
    omega
  · intro guards
    refine ⟨⟨a,fun _ _ => rfl⟩, fun b ok t other => ?_⟩
    have h := ((above_iff (edge f s t) seen a r (margin t)).mpr
      (guards t other)).2 b ok
    simp only [edge_score] at h
    omega

end EarnedShelf.Scores

namespace EarnedShelf.Majority

/-- Count a page once for each occurrence of its label. -/
private theorem remove_occurrence {r : List Nat} {i : Nat} (hi : i ∈ r) (b : Book) :
    hits r b = hits (r.erase i) b + (b i).toNat := by
  unfold hits
  rw [((List.perm_cons_erase hi).filter b).length_eq]
  cases h : b i <;> simp [h]

def parity (r : List Nat) (b : Book) : Nat := hits r b % 2

/-- Under the odd/even rule, on every book, the observed pages certify
    the shelf exactly when they cover every page of the book. -/
theorem parity_iff {r : List Nat} (nd : r.Nodup) (b : Book) (seen : List Nat) :
    (∀ c : Book, (∀ j, j ∈ seen → c j = b j) → parity r c = parity r b) ↔
    r ⊆ seen := by
  constructor
  · intro cert i hi
    apply Classical.byContradiction
    intro missing
    let c : Book := fun j => if j = i then !(b i) else b j
    have at_i : c i = !(b i) := by simp [c]
    have elsewhere (j : Nat) (ne : j ≠ i) : c j = b j := by simp [c, ne]
    have eq := cert c (fun j hj => elsewhere j (by rintro rfl; exact missing hj))
    have other : hits (r.erase i) c = hits (r.erase i) b :=
      congrArg List.length (List.filter_congr (fun j hj =>
        elsewhere j (by rintro rfl; exact nd.not_mem_erase hj)))
    unfold parity at eq
    rw [remove_occurrence hi c, remove_occurrence hi b, other, at_i] at eq
    cases h : b i <;> simp [h] at eq <;> omega
  · intro cover c agrees
    unfold parity hits
    rw [List.filter_congr (fun j hj => agrees j (cover hj))]

/-- A deterministic reader cannot distinguish another book that gives
    the same answers on the actual query path. -/
theorem path_agreement (t : Tree) (b c : Book)
    (agree : ∀ i, i ∈ t.visits b → c i = b i) : t.answer c = t.answer b := by
  induction t with
  | leaf => rfl
  | ask i next ih =>
    rw [Tree.visits] at agree
    rw [Tree.answer, Tree.answer, agree i (by simp)]
    exact ih _ (fun j hj => agree j (List.mem_cons.mpr (.inr hj)))

theorem parity_every_book {r : List Nat} (nd : r.Nodup) (t : Tree)
    (correct : ∀ b, t.answer b = decide (parity r b = 1)) (b : Book) :
    r ⊆ t.visits b := by
  apply (parity_iff nd b _).mp
  intro c agree
  have same := path_agreement t b c agree
  rw [correct, correct, decide_eq_decide] at same
  unfold parity at *
  omega

/-- The quota-one rule sends a book to the yes shelf if any page votes yes. -/
theorem any_yes_iff (r : List Nat) (b : Book) :
    shelf r 1 b = true ↔ ∃ i, i ∈ r ∧ b i = true := by
  constructor
  · intro yes
    apply Classical.byContradiction
    intro missing
    have nil : r.filter b = [] := List.filter_eq_nil_iff.mpr
      (fun i hi hb => missing ⟨i, hi, hb⟩)
    simp [shelf, hits, nil] at yes
  · rintro ⟨i, hi, hb⟩
    rw [after_vote hi, hb]
    simp [shelf]

theorem any_no_certificate {r : List Nat} {b : Book}
    (no : shelf r 1 b = false) (seen : List Nat) :
    Certificate r 1 b seen ↔ r ⊆ seen := by
  constructor
  · intro cert i hi
    apply Classical.byContradiction
    intro missing
    let c : Book := fun j => if j = i then true else b j
    have eq := cert c (fun j hj => by
      have ne : j ≠ i := by rintro rfl; exact missing hj
      simp [c, ne])
    rw [no, (any_yes_iff r c).mpr ⟨i, hi, by simp [c]⟩] at eq
    contradiction
  · intro cover c agree
    unfold shelf hits
    rw [List.filter_congr (fun j hj => agree j (cover hj))]

theorem any_yes_certificate {r : List Nat} {b : Book} (yes : shelf r 1 b = true) :
    (∃ i, i ∈ r ∧ b i = true ∧ Certificate r 1 b [i]) ∧ ¬ Certificate r 1 b [] := by
  obtain ⟨i, hi, hb⟩ := (any_yes_iff r b).mp yes
  constructor
  · refine ⟨i, hi, hb, ?_⟩
    intro c agree
    rw [yes]
    exact (any_yes_iff r c).mpr ⟨i, hi, (agree i (by simp)).trans hb⟩
  · intro cert
    have empty := cert (fun _ => false) (by simp)
    rw [yes, any_yes_iff] at empty
    simp at empty

/-- A trusted promise that every page in this book casts the same vote.
    It places no restriction on answers outside the book. -/
def Uniform (r : List Nat) (b : Book) : Prop :=
  ∀ i, i ∈ r → ∀ j, j ∈ r → b i = b j

def UnderPromise (r : List Nat) (q : Nat) (b : Book) (seen : List Nat) : Prop :=
  ∀ c : Book, Uniform r c → (∀ j, j ∈ seen → c j = b j) → shelf r q c = shelf r q b

/-- For the same nonconstant threshold as before, with a trusted uniformity
    promise the exact criterion is seeing at least one in-book page. -/
theorem uniform_iff {r : List Nat} {q : Nat} {b : Book} (uniform : Uniform r b)
    (pos : 0 < q) (cap : q ≤ r.length) (seen : List Nat) :
    UnderPromise r q b seen ↔ ∃ i, i ∈ r ∧ i ∈ seen := by
  constructor
  · intro cert
    apply Classical.byContradiction
    intro missing
    let fill := fun (v : Bool) (i : Nat) => if i ∈ r then v else b i
    have eq (v : Bool) : shelf r q (fill v) = shelf r q b := by
      apply cert
      · intro i hi j hj
        simp [fill, hi, hj]
      · intro j hj
        have out : j ∉ r := fun hr => missing ⟨j, hr, hj⟩
        simp [fill, out]
    have both := (eq false).trans (eq true).symm
    have nil : r.filter (fill false) = [] := List.filter_eq_nil_iff.mpr
      (fun j hj => by simp [fill, hj])
    have all : r.filter (fill true) = r := List.filter_eq_self.mpr
      (fun j hj => by simp [fill, hj])
    simp [shelf, hits, nil, all, cap, Nat.ne_of_gt pos] at both
  · rintro ⟨i, hi, observed⟩ c hc agree
    have same (j : Nat) (hj : j ∈ r) : c j = b j :=
      (hc j hj i hi).trans ((agree i observed).trans (uniform i hi j hj))
    unfold shelf hits
    rw [List.filter_congr same]

theorem uniform_three {b : Book} (u : Uniform [0, 1, 2] b) :
    UnderPromise [0, 1, 2] 2 b [0] ∧ ¬ UnderPromise [0, 1, 2] 2 b [] := by
  rw [uniform_iff u (by decide) (by decide), uniform_iff u (by decide) (by decide)]
  exact ⟨⟨0, by simp, by simp⟩, by simp⟩

end EarnedShelf.Majority

namespace EarnedShelf.Reading

variable {B I V S : Type} {allowed : B → Prop} {page : B → I → V} {home : B → S}
    {a : B} {seen : I → Prop}

/-- A placement is certified by an irredundant record exactly when
    each retained page is the sole observed mismatch for some rival.
    Irredundant does not mean globally shortest. -/
theorem each_page_has_a_rival (ha : allowed a) (ready : Earns allowed page home a seen) :
    (∀ i, seen i → ¬ Earns allowed page home a (fun j => seen j ∧ j ≠ i)) ↔
    ∀ i, seen i → ∃ b, allowed b ∧ home b ≠ home a ∧ page a i ≠ page b i ∧
      ∀ j, seen j → j ≠ i → page a j = page b j := by
  constructor
  · intro essential i hi
    apply Classical.byContradiction
    intro none
    apply essential i hi
    refine ⟨⟨a,actual_survives ha⟩,fun b hb => ?_⟩
    apply Classical.byContradiction
    intro wrong
    have samePages : ∀ j, seen j → j ≠ i → page a j = page b j :=
      fun j hj ne => hb.2 j ⟨hj,ne⟩
    refine none ⟨b,hb.1,wrong,?_,samePages⟩
    intro eq
    refine wrong (ready.2 b ⟨hb.1,?_⟩)
    intro j hj
    by_cases e : j = i
    · exact e.symm ▸ eq
    · exact samePages j hj e
  · intro each i hi smaller
    obtain ⟨b,hb,wrong,_,same⟩ := each i hi
    exact wrong (smaller.2 b ⟨hb,fun j hj => same j hj.1 hj.2⟩)

/-- Change the order of the requirements. A single record that works for
    EVERY text-based binary policy must determine the entire visible text.
    A particular policy can demand much less. -/
theorem all_policies_iff (ha : allowed a) :
    (∀ policy : (I → V) → Bool, Earns allowed page (fun b => policy (page b)) a seen) ↔
    ∀ b, Live allowed page a seen b → page b = page a := by
  classical
  constructor
  · intro all b hb
    have h := (all (fun text => decide (text = page a))).2 b hb
    simpa using h
  · intro complete policy
    exact ⟨⟨a,actual_survives ha⟩, fun b hb => congrArg policy (complete b hb)⟩

theorem every_policy_independent_pages (a : I → Bool) :
    (∀ policy : (I → Bool) → Bool,
      Earns (fun _ => True) (fun b : I → Bool => b) policy a seen) ↔ ∀ i, seen i := by
  classical
  constructor
  · intro hit i
    apply Classical.byContradiction
    intro miss
    let b := fun j => if j = i then !(a i) else a j
    have eq := (hit (fun t => t i)).2 b ⟨trivial, fun j hj => by
      have ne : j ≠ i := fun e => miss (e ▸ hj)
      simp [b,ne]⟩
    cases e : a i <;> simp [b,e] at eq
  · intro all policy
    refine ⟨⟨a,actual_survives trivial⟩,fun b hb => congrArg policy ?_⟩
    exact funext (fun i => (hb.2 i (all i)).symm)

end EarnedShelf.Reading

namespace EarnedShelf.Majority

open Learning

/-- Whichever way the first page votes, it earns a new fact about the
    book. No new certainty about the binary shelf has been earned yet. -/
theorem first_no (v : Bool) :
    let before := fun _ : Book => True
    let after := fun b : Book => b 0 = v
    Learns before after ∧ ¬ LearnsAbout (shelf (List.range 9) 5) before after := by
  let before := fun _ : Book => True
  let after := fun b : Book => b 0 = v
  have ok : Open after := ⟨fun _ => v, rfl⟩
  have step : Refines after before := fun _ _ => trivial
  refine ⟨(learns_iff_excludes step ok).mpr ⟨fun _ => !v,trivial,?_⟩,?_⟩
  · change ¬ (!v) = v
    cases v <;> decide
  · intro learns
    obtain ⟨s,_,no⟩ := (learns_about_iff _ step ok).mp learns
    apply no
    refine ⟨fun i => if i = 0 then v else s, by simp [after], ?_⟩
    cases v <;> cases s <;> decide

end EarnedShelf.Majority

namespace EarnedShelf.Majority

/-- Split a finite record just where its initial segment first covers all pages.
    A record can contain repeats and labels outside the book. -/
private theorem first_cover {r : List Nat} (prior path : List Nat)
    (short : ¬ r ⊆ prior) (done : r ⊆ prior ++ path) :
    ∃ (i : Nat) (pre post : List Nat), i ∈ r ∧ i ∉ pre ∧ r ⊆ i :: pre ∧
      prior ++ path = pre ++ i :: post := by
  induction path generalizing prior with
  | nil => exact (short (by simpa using done)).elim
  | cons i rest ih =>
    by_cases now : r ⊆ prior ++ [i]
    · have last : i ∈ r ∧ i ∉ prior := by
        apply Classical.byContradiction
        intro bad
        apply short
        intro j hj
        rcases List.mem_append.mp (now hj) with h | h
        · exact h
        · have eq : j = i := by simpa using h
          subst j
          exact Classical.byContradiction (fun missing => bad ⟨hj, missing⟩)
      refine ⟨i, prior, rest, last.1, last.2, ?_, rfl⟩
      intro j hj
      simpa [or_comm] using now hj
    · obtain ⟨j, pre, post, hj, fresh, covered, eq⟩ :=
        ih (prior ++ [i]) now (by simpa using done)
      exact ⟨j, pre, post, hj, fresh, covered, by simpa using eq⟩

/-- The reader must ask the same next question on any book giving the
    same answers so far. Answers after that query may diverge. -/
theorem same_next_query (t : Tree) {b c : Book} {i : Nat} {pre post : List Nat}
    (path : t.visits b = pre ++ i :: post) (agree : ∀ j, j ∈ pre → c j = b j) :
    ∃ rest, t.visits c = pre ++ i :: rest := by
  induction t generalizing pre with
  | leaf => simp [Tree.visits] at path
  | ask j next ih =>
    rw [Tree.visits] at path ⊢
    cases pre with
    | nil =>
      obtain ⟨eq, _⟩ := List.cons.inj path
      exact ⟨_, by rw [eq]; rfl⟩
    | cons h pre =>
      obtain ⟨eq, tail⟩ := List.cons.inj path
      subst h
      obtain ⟨rest, rwTail⟩ := ih (b j) tail
        (fun x hx => agree x (List.mem_cons.mpr (.inr hx)))
      exact ⟨rest, by rw [agree j (by simp), rwTail]; rfl⟩

def onlyPage (i : Nat) : Book := fun j => decide (j = i)

/-- One positive page is a complete certificate. Every exact adaptive reader
    nevertheless has a book with one positive page on which this page is the
    *last new in-book label* visited. The two paths agree through its query. -/
theorem last_positive {r : List Nat} (nd : r.Nodup) (nonempty : r ≠ [])
    (t : Tree) (ok : Solves t r 1) :
    ∃ (i : Nat) (pre noTail yesTail : List Nat),
      i ∈ r ∧ i ∉ pre ∧ (∀ j, j ∈ r → j ≠ i → j ∈ pre) ∧
      hits r (onlyPage i) = 1 ∧ Certificate r 1 (onlyPage i) [i] ∧
      t.visits (fun _ => false) = pre ++ i :: noTail ∧
      t.visits (onlyPage i) = pre ++ i :: yesTail ∧
      r ⊆ t.visits (onlyPage i) := by
  let blank : Book := fun _ => false
  have no : shelf r 1 blank = false := by
    have empty : r.filter blank = [] := List.filter_eq_nil_iff.mpr (by simp [blank])
    simp [shelf, hits, empty]
  have allRead : r ⊆ t.visits blank := by
    apply (any_no_certificate no _).mp
    intro c agree
    rw [← ok c, ← ok blank]
    exact path_agreement t blank c agree
  have start : ¬ r ⊆ [] := by
    cases r with
    | nil => contradiction
    | cons j rest => exact fun h => by simpa using h (List.mem_cons_self (a := j) (l := rest))
  obtain ⟨i, pre, noTail, hi, fresh, covered, split⟩ :=
    first_cover [] (t.visits blank) start (by simpa using allRead)
  have path : t.visits blank = pre ++ i :: noTail := by simpa using split
  have agree (j : Nat) (hj : j ∈ pre) : onlyPage i j = blank j := by
    have ne : j ≠ i := by rintro rfl; exact fresh hj
    simp [blank, onlyPage, ne]
  obtain ⟨yesTail, replay⟩ := same_next_query t path agree
  refine ⟨i, pre, noTail, yesTail, hi, fresh, ?_, ?_, ?_, path, replay, ?_⟩
  · intro j hj ne
    exact (List.mem_cons.mp (covered hj)).resolve_left ne
  · have zero : (r.erase i).filter (onlyPage i) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro j hj
      have ne : j ≠ i := by rintro rfl; exact nd.not_mem_erase hj
      simp [onlyPage, ne]
    rw [remove_occurrence hi, hits, zero]
    simp [onlyPage]
  · intro c same
    have yes : onlyPage i i = true := by simp [onlyPage]
    exact ((any_yes_iff r c).mpr ⟨i, hi, (same i (by simp)).trans yes⟩).trans
      ((any_yes_iff r _).mpr ⟨i, hi, yes⟩).symm
  · rw [replay]
    intro j hj
    rcases List.mem_cons.mp (covered hj) with eq | before
    · simp [eq]
    · exact List.mem_append.mpr (.inl before)

end EarnedShelf.Majority

namespace EarnedShelf.Gremlin

/-!
## Literal words

Positions 1..n are characters. Positions 0 and n+1 are known separators.
No actual page break inserts a character. Word characters are ASCII letters,
digits and underscore. The target is the exact lowercase word gremlin.
Any unobserved character may independently vary. A character is a different
unit of observation from a page-level yes/no verdict.
-/

abbrev Text := Nat → Char

def norm (c : Char) := if c.isAlphanum || c == '_' then c else ' '

def pattern (d : Nat) : Char := " gremlin ".toList.getD d ' '

def cell (n : Nat) (b : Text) (i : Nat) : Char :=
  if 1 ≤ i ∧ i ≤ n then norm (b i) else ' '

def Occurs (n : Nat) (b : Text) (s : Nat) : Prop :=
  s < n - 6 ∧ ∀ d, d < 9 → cell n b (s+d) = pattern d

def Has (n : Nat) (b : Text) : Prop := ∃ s, Occurs n b s

def detect (n : Nat) (b : Text) : Bool :=
  (List.range (n-6)).any fun s =>
    (List.range 9).all fun d => cell n b (s+d) == pattern d

theorem detect_iff (n : Nat) (b : Text) : detect n b = true ↔ Has n b := by
  simp [detect, List.any_eq_true, List.all_eq_true, List.mem_range, Has, Occurs]

def inPages (pages : List String) : Bool :=
  let text := (pages.map String.toList).flatten
  detect text.length (fun i => text.getD (i-1) ' ')

theorem split_hit : inPages ["a grem", "lin."] = true ∧
    inPages ["a grem"] = false ∧ inPages ["lin."] = false := by decide

theorem false_edge : inPages ["gremlin"] = true ∧ inPages ["gremlin","s"] = false ∧
    inPages ["un","gremlin"] = false ∧ inPages ["gremlin","!"] = true := by decide

def Agrees (a b : Text) (seen : List Nat) : Prop := ∀ i, i ∈ seen → b i = a i

def NoCert (n : Nat) (a : Text) (seen : List Nat) : Prop :=
  ∀ b, Agrees a b seen → ¬ Has n b

def YesCert (n : Nat) (a : Text) (seen : List Nat) : Prop :=
  ∀ b, Agrees a b seen → Has n b

/-- One certified window is enough. Text edges are free. -/
theorem one_window {n s : Nat} {a : Text} {seen : List Nat} (hit : Occurs n a s)
    (read : ∀ d, d < 9 → 1 ≤ s+d → s+d ≤ n → s+d ∈ seen) : YesCert n a seen := by
  intro b agree
  refine ⟨s,hit.1,?_⟩
  intro d hd
  rw [← hit.2 d hd]
  by_cases range : 1 ≤ s+d ∧ s+d ≤ n
  · simp [cell,range,agree _ (read d hd range.1 range.2)]
  · simp [cell,range]

/-- An x cannot fill any position in the padded pattern. -/
private theorem pattern_facts {d : Nat} (hd : d < 9) :
    norm (pattern d) = pattern d ∧ norm 'x' ≠ pattern d := by
  have h : ∀ j : Fin 9, norm (pattern j.val) = pattern j.val ∧
      norm 'x' ≠ pattern j.val := by decide
  exact h ⟨d,hd⟩

/-- A no needs at least one observed mismatch for every possible start.
    Without one, fill the unchecked part of that window to make a rival. -/
theorem no_iff {n : Nat} {a : Text} {seen : List Nat} :
    NoCert n a seen ↔ ∀ s, s < n-6 → ∃ d, d < 9 ∧ s+d ∈ seen ∧
      1 ≤ s+d ∧ s+d ≤ n ∧ norm (a (s+d)) ≠ pattern d := by
  constructor
  · intro no s hs
    apply Classical.byContradiction
    intro missing
    let b : Text := fun i => if i ∈ seen then a i else pattern (i-s)
    have same : Agrees a b seen := fun i hi => by simp [b,hi]
    apply no b same
    refine ⟨s,hs,?_⟩
    intro d hd
    by_cases rng : 1 ≤ s+d ∧ s+d ≤ n
    · rw [cell, ite_eq_left rng]
      by_cases h : s+d ∈ seen
      · rw [same _ h]
        exact Classical.byContradiction fun ne => missing ⟨d,hd,h,rng.1,rng.2,ne⟩
      · simp [b,h,(pattern_facts hd).1]
    · rw [cell, ite_eq_right rng]
      have edge : d = 0 ∨ d = 8 := by omega
      rcases edge with rfl|rfl <;> rfl
  · rintro blocked b agree ⟨s,hs,hit⟩
    obtain ⟨d,hd,mem,lo,hi,ne⟩ := blocked s hs
    have eq := hit d hd
    rw [cell, ite_eq_left ⟨lo,hi⟩, agree _ mem] at eq
    exact ne eq

/-- The converse for yes. Fill every unobserved position with x.
    A match still there must already be fully witnessed. -/
theorem yes_iff {n : Nat} {a : Text} {seen : List Nat} :
    YesCert n a seen ↔ ∃ s, Occurs n a s ∧
      ∀ d, d < 9 → 1 ≤ s+d → s+d ≤ n → s+d ∈ seen := by
  constructor
  · intro yes
    let b : Text := fun i => if i ∈ seen then a i else 'x'
    have same : Agrees a b seen := fun i hi => by simp [b,hi]
    obtain ⟨s,hs,hit⟩ := yes b same
    have read : ∀ d, d < 9 → 1 ≤ s+d → s+d ≤ n → s+d ∈ seen := by
      intro d hd lo hi
      apply Classical.byContradiction
      intro miss
      have eq := hit d hd
      rw [cell, ite_eq_left ⟨lo,hi⟩] at eq
      exact (pattern_facts hd).2 (by simpa [b,miss] using eq)
    refine ⟨s,⟨hs,?_⟩,read⟩
    intro d hd
    rw [← hit d hd]
    by_cases rng : 1 ≤ s+d ∧ s+d ≤ n
    · simp [cell,rng,same _ (read d hd rng.1 rng.2)]
    · simp [cell,rng]
  · rintro ⟨_,hit,read⟩
    exact one_window hit read

private theorem count_subset {a b : List Nat} (nd : a.Nodup) (sub : a ⊆ b) :
    a.length ≤ b.length := by
  induction a generalizing b with
  | nil => simp
  | cons i r ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have hi : i ∈ b := sub (by simp)
    have cover : r ⊆ b.erase i := by
      intro j hj
      exact (List.mem_erase_of_ne (fun (eq : j = i) => fresh (eq ▸ hj))).mpr
        (sub (List.mem_cons.mpr (.inr hj)))
    have smaller := ih tail cover
    have pos : 0 < b.length := List.length_pos_of_mem hi
    rw [List.length_erase_of_mem hi] at smaller
    rw [List.length_cons]
    omega

/-- Number of possible starts is max(n-6,0). Each observed character
    can exclude at most nine of them. -/
def price (n : Nat) := (n-6+8)/9

theorem no_lower {n : Nat} {a : Text} {seen : List Nat} (no : NoCert n a seen) :
    price n ≤ seen.length := by
  have sub : List.range (price n) ⊆ seen.map (fun i => i/9) := by
    intro j hj
    have bound := List.mem_range.mp hj
    unfold price at bound
    obtain ⟨d,hd,mem,_⟩ := no_iff.mp no (9*j) (by omega)
    exact List.mem_map.mpr ⟨9*j+d,mem,by omega⟩
  simpa using count_subset List.nodup_range sub

def stops (n : Nat) := (List.range (price n)).map (fun j => min n (9*j+8))

theorem stops_length (n : Nat) : (stops n).length = price n := by simp [stops]

theorem stops_inside {n i : Nat} (hi : i ∈ stops n) : 1 ≤ i ∧ i ≤ n := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
  have h := List.mem_range.mp hj
  unfold price at h
  omega

/-- Matching construction. Every observed x blocks nine consecutive
    starts, with the final block clipped at the end of the text. -/
theorem x_blocks (n : Nat) (a : Text) (xs : ∀ i, i ∈ stops n → a i = 'x') :
    NoCert n a (stops n) := by
  apply no_iff.mpr
  intro s hs
  let i := min n (9*(s/9)+8)
  have mem : i ∈ stops n :=
    List.mem_map.mpr ⟨s/9,List.mem_range.mpr (by unfold price; omega),rfl⟩
  have ge : s ≤ i := by unfold i; omega
  have hd : i-s < 9 := by unfold i; omega
  refine ⟨i-s,hd,?_⟩
  rw [Nat.add_sub_of_le ge, xs i mem]
  exact ⟨mem,(stops_inside mem).1,(stops_inside mem).2,(pattern_facts hd).2⟩

/-- Exact best case over ALL negative books of a fixed length. -/
theorem best_no_iff (n budget : Nat) :
    (∃ a seen, (∀ i ∈ seen, 1 ≤ i ∧ i ≤ n) ∧ seen.length ≤ budget ∧ NoCert n a seen) ↔
      price n ≤ budget := by
  constructor
  · rintro ⟨_,_,_,cost,no⟩
    exact Nat.le_trans (no_lower no) cost
  · intro h
    exact ⟨fun _ => 'x', stops n, fun _ hi => stops_inside hi,
      by rw [stops_length]; exact h, x_blocks n _ (fun _ _ => rfl)⟩

theorem middle_x (a : Text) (hx : a 8 = 'x') : NoCert 15 a [8] ∧ ¬ NoCert 15 a [] := by
  constructor
  · change NoCert 15 a (stops 15)
    apply x_blocks
    intro i hi
    change i ∈ [8] at hi
    simp only [List.mem_singleton] at hi
    exact hi.symm ▸ hx
  · intro h
    have h' := no_lower h
    exact (by decide : ¬ price 15 ≤ 0) h'

end EarnedShelf.Gremlin
