import MissingPeach.Observation

/-!
# A collection of uniquely labeled documents

All duplicate-free lists are possible. At most one item is deleted, at any position.
The surviving list is observed in full, together with a summary computed on the
original list. The split into left and right parts is hidden.
-/

namespace MissingPeach

variable {A R : Type}

structure History (A : Type) where
  left : List A
  right : List A
  lost : Option A
  clean : (left ++ right).Nodup
  fresh : ∀ a, lost = some a → a ∉ left ++ right

namespace History

def after (h : History A) : List A := h.left ++ h.right

def before (h : History A) : List A :=
  h.left ++ (h.lost.toList ++ h.right)

def keep (s : List A) (hs : s.Nodup) : History A :=
  ⟨[], s, none, hs, by simp⟩

def dropHead (x : A) (s : List A) (hs : s.Nodup) (hx : x ∉ s) : History A :=
  ⟨[], s, some x, hs, by simpa using hx⟩

theorem before_clean (h : History A) : h.before.Nodup := by
  obtain ⟨l, r, _ | a, clean, fresh⟩ := h
  · exact clean
  · change (l ++ (a :: r)).Nodup
    obtain ⟨hl, hr, dis⟩ := List.nodup_append.mp clean
    have ha := fresh a rfl
    refine List.nodup_append.mpr ⟨hl, List.nodup_cons.mpr
      ⟨fun e => ha (List.mem_append.mpr (.inr e)), hr⟩, ?_⟩
    intro x hx y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · intro eq
      exact ha (List.mem_append.mpr (.inl (eq ▸ hx)))
    · exact dis x hx y hy

end History

open History

/-- The observation does not include the deletion position or a full manifest. -/
def observe (tag : List A → R) (h : History A) : List A × R :=
  (h.after, tag h.before)

/-- If only survivors are visible, an intact explanation always exists. -/
theorem intact_alternative (h : History A) :
    Possible after lost h.after none :=
  ⟨keep h.after h.clean, rfl, rfl⟩

theorem survivors_alone_never_certify (h : History A) :
    ¬ Knows after (fun k : History A => k.lost.isSome) h.after true := by
  intro claim
  have f : false = true := claim.2 (keep h.after h.clean) rfl
  contradiction

/-- A detector exists exactly when deletion of any one item changes the tag.
The necessity compares each history with its intact survivor alternative. -/
theorem detects_iff_changes (tag : List A → R) :
    Detects (observe tag) lost ↔
      ∀ h : History A, h.lost.isSome = true → tag h.before ≠ tag h.after := by
  constructor
  · intro d h yes same
    have e : observe tag h = observe tag (keep h.after h.clean) :=
      Prod.ext rfl same
    have no : h.lost.isSome = false :=
      (recovers_iff _ _).mp d _ _ e
    rw [yes] at no
    contradiction
  · intro changes
    classical
    refine ⟨fun p => if p.2 = tag p.1 then false else true, ?_⟩
    intro h
    change (if tag h.before = tag h.after then false else true) = h.lost.isSome
    cases eq : h.lost with
    | none => simp [before, after, eq]
    | some a => exact if_neg (changes h (by simp [eq]))

/-- Start at the empty list's bit and flip exactly once per item. -/
def parityFrom (seed : Bool) : List A → Bool
  | [] => seed
  | _ :: xs => !(parityFrom seed xs)

def parity : List A → Bool := parityFrom false

theorem parity_insert (b : Bool) (l : List A) (x : A) (r : List A) :
    parityFrom b (l ++ (x :: r)) = !(parityFrom b (l ++ r)) := by
  induction l with
  | nil => rfl
  | cons y l ih => simp only [List.cons_append, parityFrom, ih]

/-- **All sufficient bits.** The only freedom on valid lists is the empty
list's bit. No symmetry assumption or fixed deletion position is required. -/
theorem one_bit_iff (tag : List A → Bool) :
    Detects (observe tag) lost ↔
      ∀ s : List A, s.Nodup → tag s = parityFrom (tag []) s := by
  constructor
  · intro d s hs
    induction s with
    | nil => rfl
    | cons a s ih =>
      obtain ⟨ha, hs⟩ := List.nodup_cons.mp hs
      have ne : tag (a :: s) ≠ tag s :=
        (detects_iff_changes tag).mp d (dropHead a s hs ha) rfl
      rw [Bool.eq_not_of_ne ne, ih hs, parityFrom]
  · intro forced
    apply (detects_iff_changes tag).mpr
    intro h yes
    rw [forced h.before h.before_clean, forced h.after h.clean]
    cases e : h.lost with
    | none => simp [e] at yes
    | some x =>
      simp only [before, after, e, Option.toList_some, List.cons_append, List.nil_append]
      rw [parity_insert]
      simp

/-- A constructive detector for either choice of seed. -/
def checkBit (seed : Bool) (p : List A × Bool) : Bool :=
  p.2 != parityFrom seed p.1

theorem checkBit_correct (seed : Bool) (h : History A) :
    checkBit seed (observe (parityFrom seed) h) = h.lost.isSome := by
  cases e : h.lost with
  | none => simp [observe, checkBit, before, after, e]
  | some x => simp [observe, checkBit, before, after, e, parity_insert]

theorem parity_detects (A : Type) :
    Detects (observe (@parity A)) lost :=
  ⟨checkBit false, checkBit_correct false⟩

/-- **Exact ambiguity.** Given any successful one-bit summary and one actual
deletion, the possible missing labels are precisely the nonsurvivors. -/
theorem possible_iff_absent {tag : List A → Bool} (d : Detects (observe tag) lost)
    (h : History A) (yes : h.lost.isSome = true) (a : A) :
    Possible (observe tag) lost (observe tag h) (some a) ↔ a ∉ h.after := by
  constructor
  · rintro ⟨k, same, gone⟩
    have eq : k.after = h.after := congrArg Prod.fst same
    rw [← eq]
    exact k.fresh a gone
  · intro absent
    have flip := (detects_iff_changes tag).mp d
    have orig := Bool.eq_not_of_ne (flip h yes)
    let k := dropHead a h.after h.clean absent
    have other : tag k.before = !(tag h.after) := Bool.eq_not_of_ne (flip k rfl)
    exact ⟨k, Prod.ext rfl (other.trans orig.symm), rfl⟩

/-- This observation needs at least two absent labels for a genuine gap.
With just one absent label, even a detection bit can reveal the identity. -/
theorem ambiguous_here_iff {tag : List A → Bool} (d : Detects (observe tag) lost)
    (h : History A) (yes : h.lost.isSome = true) :
    (Knows (observe tag) (fun k => k.lost.isSome) (observe tag h) true ∧
      ¬ (∃ a, Knows (observe tag) lost (observe tag h) (some a))) ↔
    ∃ a b, a ≠ b ∧ a ∉ h.after ∧ b ∉ h.after := by
  have notIntact : ¬ Possible (observe tag) lost (observe tag h) none := by
    rintro ⟨k, same, intact⟩
    have eq : k.lost.isSome = h.lost.isSome := (recovers_iff _ _).mp d _ _ same
    simp [intact, yes] at eq
  rw [local_gap_iff, and_iff_right notIntact]
  simp only [possible_iff_absent d h yes]

/-- With a single absent label the observer can name it on this reading. -/
theorem unique_here_iff {tag : List A → Bool} (d : Detects (observe tag) lost)
    (h : History A) (yes : h.lost.isSome = true) (a : A) :
    Knows (observe tag) lost (observe tag h) (some a) ↔
      a ∉ h.after ∧ ∀ b : A, b ∉ h.after → b = a := by
  constructor
  · intro claim
    refine ⟨h.fresh a (claim.2 h rfl), ?_⟩
    intro b absent
    obtain ⟨k, same, e⟩ := (possible_iff_absent d h yes b).2 absent
    exact Option.some.inj (e.symm.trans (claim.2 k same))
  · rintro ⟨_, unique⟩
    refine ⟨⟨h, rfl⟩, ?_⟩
    intro k same
    have eq : k.lost.isSome = h.lost.isSome := (recovers_iff _ _).mp d _ _ same
    cases e : k.lost with
    | none => simp [e, yes] at eq
    | some b => exact congrArg some (unique b ((possible_iff_absent d h yes b).1
        ⟨k, same, e⟩))

end MissingPeach
