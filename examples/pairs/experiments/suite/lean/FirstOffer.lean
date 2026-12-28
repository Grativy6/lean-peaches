import TheCostOfRemembering

namespace FirstOffer
open TheCostOfRemembering

def zero := 0
def one := 1
def four := 4
def five := 5
def sixteen := 16
def seventeen := 17
def yes := true
def no := false
def eqB (b c : Bool) := b = c
def leN (a b : Nat) := a ≤ b
def succN (n : Nat) := n + 1
def power (n : Nat) := 2^n
def both (p q : Prop) := p ∧ q
def either (p q : Prop) := p ∨ q
def implies (p q : Prop) := p → q
def iffP (p q : Prop) := p ↔ q
def deny (p : Prop) := ¬ p
def allN (p : Nat → Prop) := ∀ i, p i
def allId (n : Nat) (p : Fin n → Prop) := ∀ i, p i
def allHistory (n : Nat) (p : List (Fin n) → Prop) := ∀ h, p h
def someMachine (n m : Nat) (p : Listener (Fin n) (Fin m) → Prop) := ∃ L, p L

-- Keep the newest event at the head. The old listener consumes oldest first.
def ask (n m : Nat) (L : Listener (Fin n) (Fin m)) (h : List (Fin n)) (i : Fin n) :=
  says L h.reverse i
def fresh (n : Nat) (h : List (Fin n)) (i : Fin n) := i ∉ h

def allowed {α : Type} : List α → Prop
  | [] => True
  | i :: h => (i ∉ h ∨ h.head? = some i) ∧ allowed h

def blocks (n : Nat) (h : List (Fin n)) (i : Fin n) := allowed (i :: h)
def oneRun : List Nat := [0,0,0]
def doubleRun : List Nat := [1,1,0,0]
def separated : List Nat := [0,1,0]
def allMask (n : Nat) (p : (Fin n → Bool) → Prop) := ∀ f, p f
def someHistory (n : Nat) (p : List (Fin n) → Prop) := ∃ h, p h
def present (n : Nat) (h : List (Fin n)) (i : Fin n) := i ∈ h
def sameId (n : Nat) (i j : Fin n) := i = j
def latest (n : Nat) (h : List (Fin n)) (i : Fin n) := h.head? = some i

def Serves : Nat → Nat → Bool → Prop :=
fun n slots free =>
  someMachine n slots (fun L =>
    allHistory n (fun h => allId n (fun i =>
      implies (either (eqB free yes) (blocks n h i))
        (iffP (eqB (ask n slots L h i) yes) (fresh n h i)))))

def StateLaw : Prop :=
allN (fun n => allN (fun slots =>
  iffP (Serves n slots yes) (leN (power n) slots)))

def BitLaw : Prop :=
allN (fun n => allN (fun b =>
  iffP (Serves n (power b) yes) (leN n b)))

def NextLaw : Prop :=
allN (fun n => allN (fun slots =>
  iffP (Serves n slots no) (leN (succN n) slots)))

def BudgetLaw : Prop :=
allN (fun n => allN (fun b =>
  iffP (Serves n (power b) no) (leN (succN n) (power b))))

def PriceLaw : Prop :=
both (Serves seventeen (power seventeen) yes)
  (both (deny (Serves seventeen (power sixteen) yes))
    (both (Serves seventeen (power five) no)
      (deny (Serves seventeen (power four) no))))

def EmptyLaw : Prop :=
both (Serves zero one no) (deny (Serves zero zero no))

def PatternLaw : Prop :=
both (allowed oneRun) (both (allowed doubleRun) (deny (allowed separated)))

def AuditLaw : Prop :=
allN (fun n => allHistory n (fun h => allHistory n (fun g =>
  implies (allowed h) (implies (allowed g)
    (iffP
      (allId n (fun i => both (iffP (fresh n h i) (fresh n g i))
                              (iffP (blocks n h i) (blocks n g i))))
      (allId n (fun i => both (iffP (fresh n h i) (fresh n g i))
                              (iffP (latest n h i) (latest n g i)))))))))

def RangeLaw : Prop :=
allN (fun n => allId n (fun i => allMask n (fun keep =>
  someHistory n (fun h => both (allowed h) (both (latest n h i)
    (allId n (fun j => iffP (present n h j)
      (either (sameId n j i) (eqB (keep j) yes)))))))))

theorem original (n slots : Nat) :
    Serves n slots yes ↔ ∃ L : Listener (Fin n) (Fin slots), FirstOnly L := by
  constructor
  · rintro ⟨L, ok⟩
    refine ⟨L, ?_⟩
    intro h i
    simpa only [eqB, ask, List.reverse_reverse, yes, fresh, List.mem_reverse, iffP] using
      ok h.reverse i (Or.inl rfl)
  · rintro ⟨L, ok⟩
    refine ⟨L, ?_⟩
    intro h i _
    simpa only [eqB, ask, yes, fresh, List.mem_reverse, iffP] using ok h.reverse i

theorem state_law : StateLaw := by
  intro n m
  exact (original n m).trans states_iff

theorem bit_law : BitLaw := by
  intro n b
  exact (original n (2^b)).trans bits_iff

/-- The start state and every one-offer history have different next-answer rows. -/
theorem need_last {n m : Nat} (h : Serves n m no) : n + 1 ≤ m := by
  obtain ⟨L, ok⟩ := h
  have initial (j : Fin n) : L.charge L.start j = true :=
    (ok [] j (Or.inr (by simp [blocks, allowed]))).mpr (by simp [fresh])
  have after_one (i j : Fin n) :
      L.charge (L.next L.start i) j = true ↔ j ≠ i := by
    have can : blocks n [i] j := by
      by_cases e : j = i
      · subst j; simp [blocks, allowed]
      · simp [blocks, allowed, e]
    simpa [eqB, ask, says, after, fresh, yes, iffP] using ok [i] j (Or.inr can)
  let mark : Fin n → Fin m := L.next L.start
  have different (i : Fin n) : L.start ≠ mark i := by
    intro e
    have a := initial i
    rw [e] at a
    exact (after_one i i).mp a rfl
  have inj : Function.Injective mark := by
    intro i j same
    apply Classical.byContradiction
    intro ne
    have a : L.charge (mark j) i = true := (after_one j i).mpr ne
    rw [← same] at a
    exact (after_one i i).mp a rfl
  have unique : (L.start :: (List.finRange n).map mark).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.pairwise_map.mpr ((List.nodup_finRange _).imp inj.ne)⟩
    intro mem
    obtain ⟨i, _, e⟩ := List.mem_map.mp mem
    exact different _ e.symm
  have sub : L.start :: (List.finRange n).map mark ⊆ List.finRange m :=
    fun i _ => List.mem_finRange i
  simpa using unique.length_le_of_subset sub

def lastOnly {n m : Nat} (room : n + 1 ≤ m) : Listener (Fin n) (Fin m) where
  start := ⟨0, by omega⟩
  next _ i := ⟨i.val+1, by omega⟩
  charge q i := decide (q.val ≠ i.val + 1)

theorem last_works {n m : Nat} (room : n + 1 ≤ m) : Serves n m no := by
  refine ⟨lastOnly room, ?_⟩
  intro h i admissible
  have good : allowed (i :: h) := admissible.elim (by simp [eqB,no,yes]) id
  cases h with
  | nil => simp [iffP, eqB, fresh, ask, says, after, lastOnly, yes]
  | cons j tail =>
    have cases' : i ∉ j :: tail ∨ (j :: tail).head? = some i := good.1
    change says (lastOnly room) (j :: tail).reverse i = true ↔ i ∉ j :: tail
    simp only [says, after, List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil, lastOnly, decide_eq_true_eq]
    have iffne : j.val+1 ≠ i.val+1 ↔ j ≠ i := by simp [Ne, Fin.ext_iff]
    rw [iffne]
    rcases cases' with fresh' | same
    · exact ⟨fun _ => fresh', fun _ e => fresh' (List.mem_cons.mpr (.inl e.symm))⟩
    · simp only [List.head?_cons, Option.some.injEq] at same
      subst j
      simp

theorem next_law : NextLaw := by
  intro n slots
  exact ⟨need_last, last_works⟩

theorem budget_law : BudgetLaw := by
  intro n b
  exact next_law n (power b)

theorem price_law : PriceLaw := by
  exact ⟨(bit_law _ _).mpr (by decide : 17 ≤ 17),
    fun h => (by decide : ¬ 17 ≤ 16) ((bit_law _ _).mp h),
    (budget_law _ _).mpr (by decide : 18 ≤ 32),
    fun h => (by decide : ¬ 18 ≤ 16) ((budget_law _ _).mp h)⟩

theorem empty_law : EmptyLaw := by
  exact ⟨(next_law _ _).mpr (by decide : 1 ≤ 1),
    fun h => (by decide : ¬ 1 ≤ 0) ((next_law _ _).mp h)⟩

theorem pattern_law : PatternLaw := by
  simp [PatternLaw, both, oneRun, doubleRun, separated, allowed, deny]

theorem latest_iff {n : Nat} (h : List (Fin n)) (i : Fin n) (good : allowed h) :
    latest n h i ↔ blocks n h i ∧ ¬ fresh n h i := by
  constructor
  · intro head
    refine ⟨⟨Or.inr head, good⟩, ?_⟩
    cases h with
    | nil => simp [latest] at head
    | cons j t =>
      simp only [latest, List.head?_cons, Option.some.injEq] at head
      subst j
      simp [fresh]
  · rintro ⟨block, seen⟩
    exact block.1.resolve_left seen

theorem audit_law : AuditLaw := by
  intro n h g hh hg
  constructor
  · intro same i
    obtain ⟨a,b⟩ := same i
    exact ⟨a, (latest_iff h i hh).trans
      ((and_congr b (not_congr a)).trans (latest_iff g i hg).symm)⟩
  · intro same i
    obtain ⟨a,b⟩ := same i
    exact ⟨a, and_congr (or_congr a b) (iff_of_true hh hg)⟩

theorem simple_allowed {n : Nat} (h : List (Fin n)) (d : h.Nodup) : allowed h := by
  induction h with
  | nil => trivial
  | cons i h ih =>
    have pair := List.nodup_cons.mp d
    exact ⟨Or.inl pair.1, ih pair.2⟩

theorem range_law : RangeLaw := by
  intro n i keep
  let keep' := fun j => decide (j ≠ i) && keep j
  let earlier := (List.finRange n).filter keep'
  refine ⟨i :: earlier, simple_allowed _ ?_, rfl, ?_⟩
  · refine List.nodup_cons.mpr ⟨?_, List.Pairwise.filter keep' (List.nodup_finRange _)⟩
    simp [earlier, keep']
  · intro j
    by_cases e : j = i <;> simp [present, earlier, keep', iffP, either, sameId, eqB, yes, e]

end FirstOffer
