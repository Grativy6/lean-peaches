import Std

/-!
# The Lawmarker
Christopher D. Pang's question, formalized with Hearthline. Lean 4.24.0, Std.

A case is held fixed while different versions of a rule are applied to it.
Version 0 is the selected baseline. Each transition i goes from i to i+1.
An exemption here means a verdict difference against that baseline.
Authorship, authority, intent and the choice of baseline are separate inputs.

Part 1 works for arbitrary predicates. Part 2 assumes an integer action x
passes exactly when x ≤ a date's cap. Part 3 treats an additional, explicitly
specified replay without the actor's intervention.
-/

namespace Lawmarker

/-- An exact yes/no audit exists precisely when no two admissible histories
look alike to the auditor but disagree on the question. The reverse direction
constructs a logical classifier, without promising an efficient algorithm. -/
theorem audit_iff {H E : Type} (valid : H → Prop) (report : H → E) (claim : H → Prop) :
    (∃ flag : E → Bool, ∀ h, valid h → (flag (report h) = true ↔ claim h)) ↔
    ∀ a b, valid a → valid b → report a = report b → (claim a ↔ claim b) := by
  classical
  constructor
  · rintro ⟨flag, ok⟩ a b ha hb same
    rw [← ok a ha, ← ok b hb, same]
  · intro consistent
    refine ⟨fun r => decide (∃ a, valid a ∧ report a = r ∧ claim a), ?_⟩
    intro h hh
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨a, ha, same, yes⟩
      exact (consistent a h ha hh same).mp yes
    · exact fun yes => ⟨h, hh, rfl, yes⟩

section History

variable {Case : Type}

/-- The same case passes now and failed the original rule. -/
def Benefit (rule : Nat → Case → Prop) (t : Nat) (x : Case) : Prop :=
  ¬rule 0 x ∧ rule t x

/-- A real switch from refusal to permission, with no subsequent refusal
of this same case through the time at which it was used. -/
def Enabling (p : Nat → Prop) (t i : Nat) : Prop :=
  i < t ∧ ¬p i ∧ ∀ j, i < j → j ≤ t → p j

theorem last_exists {p : Nat → Prop} {t : Nat}
    (before : ¬p 0) (now : p t) : ∃ i, Enabling p t i := by
  induction t with
  | zero => exact (before now).elim
  | succ n ih =>
    by_cases prev : p n
    · obtain ⟨i, hi, fails, rest⟩ := ih prev
      refine ⟨i, by omega, fails, ?_⟩
      intro j ij je
      by_cases h : j = n + 1
      · exact h.symm ▸ now
      · exact rest j ij (by omega)
    · refine ⟨n, by omega, prev, ?_⟩
      intro j nj je
      have h : j = n + 1 := by omega
      exact h.symm ▸ now

theorem last_unique {p : Nat → Prop} {t i j : Nat}
    (a : Enabling p t i) (b : Enabling p t j) : i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact (b.2.1 (a.2.2 j h (Nat.le_of_lt b.1))).elim
  · exact h
  · exact (a.2.1 (b.2.2 i h (Nat.le_of_lt a.1))).elim

/-- Retain the initial refusal. A later restoration alone would pass
the last-switch test even for cases that were allowed from the start. -/
theorem benefit_iff (rule : Nat → Case → Prop) (t : Nat) (x : Case) :
    Benefit rule t x ↔
    ¬rule 0 x ∧ ∃ i, Enabling (fun j => rule j x) t i ∧
      ∀ k, Enabling (fun j => rule j x) t k → k = i := by
  constructor
  · rintro ⟨old, live⟩
    obtain ⟨i, hi⟩ := last_exists (p := fun j => rule j x) (t := t) old live
    exact ⟨old, i, hi, fun _ hk => last_unique hk hi⟩
  · rintro ⟨old, i, hi, _⟩
    exact ⟨old, hi.2.2 t hi.1 (Nat.le_refl _)⟩

/-- If every logged action passed, an original refusal of any such action
is already necessary and sufficient. The live thresholds need not be known. -/
theorem all_green_iff (rule : Nat → Case → Prop) (act : Nat → Case) (endAt : Nat)
    (green : ∀ t, t ≤ endAt → rule t (act t)) :
    (∃ t, t ≤ endAt ∧ Benefit rule t (act t)) ↔
    ∃ t, t ≤ endAt ∧ ¬rule 0 (act t) := by
  constructor
  · rintro ⟨t, ht, old, _⟩
    exact ⟨t, ht, old⟩
  · rintro ⟨t, ht, old⟩
    exact ⟨t, ht, old, green t ht⟩

/-- The general staircase. Even yesterday's rule approves each action.
From date 2 onward every action fails the original test. -/
theorem staircase (b : Nat) :
    (∀ t : Nat, b + t ≤ (b+1) + t) ∧
    (∀ t : Nat, b + (t+1) ≤ (b+1) + t) ∧
    (∀ t : Nat, Benefit (fun j x => x ≤ (b+1)+j) t (b+t) ↔ 2 ≤ t) := by
  unfold Benefit
  exact ⟨by omega, by omega, by omega⟩

/-- A temporary tightening followed by restoration. -/
theorem restoration :
    Enabling (fun i => i ≠ 1) 2 1 ∧
    ¬Benefit (fun i (_ : Unit) => i ≠ 1) 2 () := by
  exact ⟨⟨by decide, by decide, fun j h _ => by omega⟩,
    fun h => h.1 (by decide)⟩

/-- At date 3 the very same action 7 last became possible at 2 → 3,
even though it was also allowed at date 1. -/
abbrev oscillating (t x : Nat) : Prop := x ≤ if t = 0 ∨ t = 2 then 5 else 8

theorem oscillation :
    Benefit oscillating 3 7 ∧ Enabling (fun j => oscillating j 7) 3 2 := by
  refine ⟨⟨by decide, by decide⟩, by decide, by decide, ?_⟩
  intro j h le
  have hj : j = 3 := by omega
  subst j
  decide

end History
/-! ## Exact fixed probes for an integer line

T indexes the later dates. A cap can take any value in 0,…,N on each
date independently. A fixed probe at (t,x) reads whether x ≤ cap t.
The decoder knows the schedule and target but only sees selected answers.
We permit every Boolean decoder, including noncomputable ones. A zero
target at a date means skip it. Targets above N cannot be met.
-/
namespace Probe

variable {T : Type}
abbrev Schedule (T : Type) := T → Nat → Prop

def Bounded (N : Nat) (cap : T → Nat) : Prop := ∀ t, cap t ≤ N

def view (S : Schedule T) (cap : T → Nat) : T → Nat → Prop :=
  fun t x => S t x ∧ x ≤ cap t

def Detects (N : Nat) (S : Schedule T) (property : (T → Nat) → Prop) : Prop :=
  ∃ flag : (T → Nat → Prop) → Bool, ∀ cap, Bounded N cap →
    (flag (view S cap) = true ↔ property cap)

theorem detects_iff (N : Nat) (S : Schedule T) (property : (T → Nat) → Prop) :
    Detects N S property ↔
    ∀ a b, Bounded N a → Bounded N b → view S a = view S b → (property a ↔ property b) :=
  audit_iff (Bounded N) (view S) property

def Hit (target cap : T → Nat) : Prop :=
  ∃ t, 0 < target t ∧ target t ≤ cap t

/-- A missing boundary probe admits a pair of histories with opposite
answers. Their complete pass/fail tables differ at only that one cell. -/
theorem missing_pair {N : Nat} {S : Schedule T} {target : T → Nat} {i : T}
    (pos : 0 < target i) (ok : target i ≤ N) (missing : ¬S i (target i)) :
    ∃ a b, Bounded N a ∧ Bounded N b ∧ view S a = view S b ∧
      ¬ Hit target a ∧ Hit target b := by
  classical
  let a := fun t : T => if t = i then target i - 1 else 0
  let b := fun t : T => if t = i then target i else 0
  refine ⟨a, b, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    dsimp [a]
    split <;> omega
  · intro t
    dsimp [b]
    split <;> omega
  · funext t x
    apply propext
    by_cases h : t = i
    · subst t
      by_cases hx : x = target i
      · subst x
        simp [view, missing]
      · have e : (x ≤ target i - 1) ↔ x ≤ target i := by omega
        simp only [view, a, b, if_pos rfl, e]
    · simp [view, a, b, h]
  · rintro ⟨t, p, h⟩
    by_cases eq : t = i
    · subst t
      simp [a] at h
      omega
    · simp [a, eq] at h
      omega
  · exact ⟨i, pos, by simp [b]⟩

/-- Necessary and sufficient, even for a detector answering only "ever?". -/
theorem target_iff (N : Nat) (S : Schedule T) (target : T → Nat) :
    Detects N S (Hit target) ↔ ∀ t, 0 < target t → target t ≤ N → S t (target t) := by
  classical
  constructor
  · rintro ⟨flag, spec⟩ i pos ok
    apply Classical.byContradiction
    intro omits
    obtain ⟨a, b, ba, bb, same, no, yes⟩ := missing_pair pos ok omits
    have h := (spec b bb).mpr yes
    rw [← same] at h
    exact no ((spec a ba).mp h)
  · intro covers
    refine ⟨fun r => decide (∃ t, 0 < target t ∧ r t (target t)), ?_⟩
    intro cap valid
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨i, pos, _, h⟩
      exact ⟨i, pos, h⟩
    · rintro ⟨i, pos, h⟩
      exact ⟨i, pos, covers i pos (Nat.le_trans h (valid i)), h⟩

def Wider (base : Nat) (cap : T → Nat) : Prop := ∃ t, base < cap t

/-- Knowing the baseline reduces the exact minimum to one specific probe
per date, unless widening is impossible. -/
theorem wider_iff (N base : Nat) (S : Schedule T) :
    Detects N S (Wider base) ↔ (base < N → ∀ t, S t (base+1)) := by
  have h : (Wider base : (T → Nat) → Prop) = Hit (fun _ => base+1) := by
    funext cap
    simp only [Wider, Hit, Nat.zero_lt_succ, true_and, Nat.succ_le_iff]
  rw [h, target_iff]
  exact ⟨fun c hb t => c t (by omega) (by omega),
    fun c t _ hn => c (by omega) t⟩

/-- The schedule is fixed first. The baseline may be given to the
decoder later. In that order, each positive level at each date is essential. -/
theorem all_baselines_iff (N : Nat) (S : Schedule T) :
    (∀ b, b ≤ N → Detects N S (Wider b)) ↔
    ∀ t x, 0 < x → x ≤ N → S t x := by
  constructor
  · intro h t x hp hn
    have p := (wider_iff N (x-1) S).mp (h (x-1) (by omega)) (by omega) t
    rwa [show x-1+1 = x by omega] at p
  · intro h b _
    exact (wider_iff N b S).mpr (fun hb t => h t _ (by omega) (by omega))

/-- These actions are known. The actual live verdicts are NOT supplied. -/
def Used (base : Nat) (act cap : T → Nat) : Prop :=
  ∃ t, base < act t ∧ act t ≤ cap t

theorem used_iff (N base : Nat) (S : Schedule T) (act : T → Nat) :
    Detects N S (Used base act) ↔
    ∀ t, base < act t → act t ≤ N → S t (act t) := by
  let target := fun t => if base < act t then act t else 0
  have eq : Used base act = Hit target := by
    funext cap
    apply propext
    constructor
    · rintro ⟨t, h, p⟩
      exact ⟨t, by simpa only [target, if_pos h] using Nat.lt_of_le_of_lt (Nat.zero_le base) h,
        by simpa only [target, if_pos h] using p⟩
    · rintro ⟨t, h, p⟩
      by_cases ht : base < act t
      · exact ⟨t, ht, by simpa only [target, if_pos ht] using p⟩
      · simp [target, ht] at h
  rw [eq, target_iff]
  constructor
  · intro c t h hn
    have e : target t = act t := if_pos h
    rw [← e]
    exact c t (by omega) (by omega)
  · intro c t h hn
    by_cases ht : base < act t
    · have e : target t = act t := if_pos ht
      rw [e]
      exact c t ht (by omega)
    · simp [target, ht] at h

/-- If the actions will only be disclosed later, every level above the
baseline is needed, even when the decoder will be told all the actions. -/
theorem all_actions_iff (N base : Nat) (S : Schedule T) :
    (∀ act : T → Nat, Bounded N act → Detects N S (Used base act)) ↔
    ∀ t x, base < x → x ≤ N → S t x := by
  constructor
  · intro h t x hb hn
    exact (used_iff N base S (fun _ => x)).mp (h _ (fun _ => hn)) t hb hn
  · intro h act _
    exact (used_iff N base S act).mpr (fun t => h t (act t))

end Probe

/-! ## Who held the marker?

Each transition i → i+1 writes an absolute rule. In a specified replay
we skip the subject's writes and leave everyone else's writes, and the
case evaluated, fixed. This is a controlled comparison. It assumes other
writes do not react to the removal. It says nothing about motives or about
unlogged influence over somebody else's edits. -/
namespace Author

/-- Index of the latest surviving version, or 0 if all edits are skipped. -/
noncomputable def anchor (own : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i+1 => if own i then anchor own i else i+1

theorem anchor_le (own : Nat → Bool) (t : Nat) : anchor own t ≤ t := by
  induction t with
  | zero => exact Nat.le_refl 0
  | succ i ih =>
    rw [anchor]
    split <;> omega

/-- Under a different attribution, any earlier version can be the
surviving one. Declare all writes strictly after version j to be ours. -/
theorem anchor_suffix (j t : Nat) (h : j ≤ t) :
    anchor (fun i => decide (j ≤ i)) t = j := by
  induction t with
  | zero =>
    have : j = 0 := by omega
    exact this.symm
  | succ n ih =>
    by_cases a : j ≤ n
    · rw [anchor, if_pos (decide_eq_true a), ih a]
    · have e : j = n + 1 := by omega
      rw [anchor, if_neg (by simpa using a)]
      exact e.symm

theorem after_anchor {own : Nat → Bool} {i t : Nat}
    (h : anchor own t ≤ i) (lt : i < t) : own i = true := by
  induction t with
  | zero => omega
  | succ n ih =>
    rw [anchor] at h
    split at h
    · rename_i e
      by_cases eq : i = n
      · exact eq.symm ▸ e
      · exact ih h (by omega)
    · omega

/-- Did the verdict require the subject's edits collectively in this replay? -/
def MadeDifference (pass : Nat → Prop) (own : Nat → Bool) (t : Nat) : Prop :=
  pass t ∧ ¬pass (anchor own t)

theorem subject_last_flip {p : Nat → Prop} {own : Nat → Bool} {t : Nat}
    (gain : MadeDifference p own t) :
    ∃ i, Enabling p t i ∧ own i = true ∧ ∀ k, Enabling p t k → k = i := by
  let j := anchor own t
  have h : j ≤ t := anchor_le _ _
  have shifted : (fun n => p (j + n)) (t-j) := by
    dsimp
    rw [Nat.add_sub_of_le h]
    exact gain.1
  obtain ⟨a, ha, fails, onwards⟩ := last_exists
    (p := fun n => p (j+n)) (t := t-j) (by simpa [j] using gain.2) shifted
  have enabled : Enabling p t (j+a) := by
    refine ⟨by omega, fails, ?_⟩
    intro k hk kt
    have atK := onwards (k-j) (by omega) (by omega)
    change p (j + (k - j)) at atK
    rwa [Nat.add_sub_of_le (show j ≤ k by omega)] at atK
  exact ⟨_, enabled, after_anchor (show j ≤ j+a by omega) enabled.1,
    fun _ other => last_unique other enabled⟩

/-- Complete unlabelled policy history cannot resolve a positive
attribution in general. Exactly when do all possible edit labels agree? -/
theorem attribution_iff (p : Nat → Prop) (t : Nat) :
    (∀ a b, MadeDifference p a t ↔ MadeDifference p b t) ↔
    (p t → ∀ j, j ≤ t → p j) := by
  constructor
  · intro same live j hj
    apply Classical.byContradiction
    intro rejected
    have yes : MadeDifference p (fun i => decide (j ≤ i)) t :=
      ⟨live, by rwa [anchor_suffix j t hj]⟩
    have no := (same _ (fun i => decide (t ≤ i))).mp yes
    exact no.2 (by rwa [anchor_suffix t t (Nat.le_refl _)])
  · intro ok a b
    have never : ∀ who, ¬MadeDifference p who t :=
      fun who h => h.2 (ok h.1 _ (anchor_le who t))
    exact ⟨fun h => (never a h).elim, fun h => (never b h).elim⟩

/-- Even a subject-authored last switch need not imply a replay difference.
For this case the baseline rejects, an outsider approves, then the subject
rejects and restores permission. Removing both subject edits leaves approval. -/
theorem author_of_flip_is_not_enough :
    let p := fun t : Nat => t = 1 ∨ t = 3
    let own := fun i : Nat => decide (1 ≤ i)
    ¬p 0 ∧ Enabling p 3 2 ∧ own 2 = true ∧ ¬MadeDifference p own 3 := by
  dsimp only
  refine ⟨by decide, ⟨by decide, by decide, ?_⟩, by decide, ?_⟩
  · intro j h ht
    exact Or.inr (by omega)
  · intro h
    exact h.2 (Or.inl rfl)

/-! ## Exactly which edit labels must be kept?

Fix the complete sequence p of outcomes for the case under review.
Choose a set of edits to label before seeing the identities of the writers.
A logged bit says whether the subject wrote that version. -/

/-- An outside write followed exclusively by the subject's writes. -/
theorem anchor_outside {own : Nat → Bool} {i t : Nat}
    (before : i < t) (outsider : own i = false)
    (rest : ∀ k, i < k → k < t → own k = true) :
    anchor own t = i + 1 := by
  induction t with
  | zero => omega
  | succ n ih =>
    rw [anchor]
    by_cases h : i = n
    · subst n
      simp [outsider]
    · rw [if_pos (rest n (by omega) (by omega))]
      exact ih (by omega) (fun k hk kn => rest k hk (by omega))

def Enough (p : Nat → Prop) (t : Nat) (log : Nat → Prop) : Prop :=
  ∀ a b : Nat → Bool, (∀ i, i < t → log i → a i = b i) →
    (MadeDifference p a t ↔ MadeDifference p b t)

/-- Once a contrary earlier verdict exists, even a later write repeating
the current verdict can determine whether that verdict survives deletion. -/
theorem labels_iff (p : Nat → Prop) (t : Nat) (log : Nat → Prop) :
    Enough p t log ↔
      (p t → ∀ i, i < t → (∃ j, j ≤ i ∧ ¬(p j ↔ p (i+1))) → log i) := by
  classical
  constructor
  · intro works pass i hi
    rintro ⟨j, hj, conflict⟩
    apply Classical.byContradiction
    intro miss
    let a := fun k => decide (j ≤ k)
    let b := fun k => if k = i then false else a k
    have same : ∀ k, k < t → log k → a k = b k := by
      intro k _ recorded
      have ne : k ≠ i := fun eq => miss (eq ▸ recorded)
      simp [b, ne]
    have left : anchor a t = j := anchor_suffix j t (by omega)
    have right : anchor b t = i + 1 := by
      apply anchor_outside hi (by simp [b])
      intro k hk _
      simp [b, a, show k ≠ i by omega, show j ≤ k by omega]
    have answer := works a b same
    unfold MadeDifference at answer
    rw [left, right, and_iff_right pass, and_iff_right pass] at answer
    apply conflict
    exact ⟨fun pj => Classical.byContradiction (fun n => answer.mpr n pj),
           fun pi => Classical.byContradiction (fun n => answer.mp n pi)⟩
  · intro covers a b agree
    by_cases live : p t
    · have compare : ∀ n, n ≤ t → (p (anchor a n) ↔ p (anchor b n)) := by
        intro n
        induction n with
        | zero => intro _; exact Iff.rfl
        | succ i ih =>
          intro hi
          by_cases known : log i
          · rw [anchor, anchor, agree i hi known]
            split
            · exact ih (by omega)
            · exact Iff.rfl
          · have uniform : ∀ k, k ≤ i+1 → (p k ↔ p (i+1)) := by
              intro k hk
              by_cases eq : k = i+1
              · rw [eq]
              · exact Classical.byContradiction fun diff =>
                  known (covers live i hi ⟨k, by omega, diff⟩)
            exact (uniform _ (anchor_le a _)).trans (uniform _ (anchor_le b _)).symm
      unfold MadeDifference
      exact and_congr Iff.rfl (not_congr (compare t (Nat.le_refl _)))
    · simp [MadeDifference, live]

/-- Equivalent chronological reading. For a final pass, keep every label
from the first version change on this case through the decision. -/
theorem suffix_iff (p : Nat → Prop) (t : Nat) (log : Nat → Prop) :
    Enough p t log ↔
      (p t → ∀ i, i < t → (∃ j, j ≤ i+1 ∧ ¬(p j ↔ p 0)) → log i) := by
  classical
  rw [labels_iff]
  constructor
  · intro covers live i hi
    rintro ⟨j, hj, changed⟩
    apply covers live i hi
    by_cases endSame : p (i+1) ↔ p 0
    · have ne : j ≠ i+1 := fun eq => changed (eq.symm ▸ endSame)
      exact ⟨j, by omega, fun e => changed (e.trans endSame)⟩
    · exact ⟨0, Nat.zero_le _, fun e => endSame e.symm⟩
  · intro covers live i hi
    rintro ⟨j, hj, diff⟩
    apply covers live i hi
    by_cases endSame : p (i+1) ↔ p 0
    · exact ⟨j, by omega, fun e => diff (e.trans endSame.symm)⟩
    · exact ⟨i+1, Nat.le_refl _, endSame⟩

/-- A report consists of just the writer labels for the selected past edits. -/
def report (t : Nat) (log : Nat → Prop) (own : Nat → Bool) :
    {i : Nat // i < t ∧ log i} → Bool := fun i => own i.val

/-- Give the exact suffix rule in terms of an actual Boolean auditor.
For fixed p, its only remaining input is the selected labels. -/
theorem auditor_iff (p : Nat → Prop) (t : Nat) (log : Nat → Prop) :
    (∃ flag : ({i : Nat // i < t ∧ log i} → Bool) → Bool, ∀ own,
      flag (report t log own) = true ↔ MadeDifference p own t) ↔
    (p t → ∀ i, i < t → (∃ j, j ≤ i+1 ∧ ¬(p j ↔ p 0)) → log i) := by
  rw [← suffix_iff p t log]
  have bridge := audit_iff (fun _ => True) (report t log) (fun a => MadeDifference p a t)
  simp only [true_implies] at bridge
  rw [bridge]
  constructor
  · intro h a b agree
    exact h a b (funext fun i => agree i.val i.property.1 i.property.2)
  · intro h a b same
    exact h a b (fun i hi li => congrFun same ⟨i, hi, li⟩)

end Author
end Lawmarker
