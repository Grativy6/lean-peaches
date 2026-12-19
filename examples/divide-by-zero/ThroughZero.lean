/- What crosses zero?
   Chris Pang and Hearthline_Work, with a question from Prompter.
   Lean 4, default Init only.

   A history h leaves a visible observation see h and a saved record keep h.
   The next reader must recover aim h exactly. An unused input may return none.
-/
namespace ThroughZero

variable {H V D C : Type}

def Enough (see : H → V) (aim : H → D) (keep : H → C) : Prop :=
  ∃ read : V → C → Option D, ∀ h, read (see h) (keep h) = some (aim h)

def Fits (see : H → V) (aim : H → D) (slots : Nat) : Prop :=
  ∃ keep : H → Fin slots, Enough see aim keep

def center {H : Type} (_ : H) : Unit := ()

/-- The only forbidden collision is one that changes the answer. -/
theorem enough_iff (see : H → V) (aim : H → D) (keep : H → C) :
    Enough see aim keep ↔
    ∀ x y, see x = see y → keep x = keep y → aim x = aim y := by
  constructor
  · rintro ⟨read, ok⟩ x y hv hc
    exact Option.some.inj (calc
      some (aim x) = read (see x) (keep x) := (ok x).symm
      _ = read (see y) (keep y) := by rw [hv, hc]
      _ = some (aim y) := ok y)
  · intro compatible
    classical
    let matchAt := fun (v : V) (c : C) (x : H) => see x = v ∧ keep x = c
    refine ⟨fun v c => if e : ∃ x, matchAt v c x then
      some (aim (Classical.choose e)) else none, ?_⟩
    intro x
    have e : ∃ y, matchAt (see x) (keep x) y := ⟨x, rfl, rfl⟩
    dsimp only
    rw [dite_eq_left e]
    have witness := Classical.choose_spec e
    exact congrArg some (compatible _ _ witness.1 witness.2)

/-- The exits that could still be right when the visible trace is v. -/
def Possible (see : H → V) (aim : H → D) (v : V) :=
  {d : D // ∃ h, see h = v ∧ aim h = d}

/-- The sharp cost for arbitrary traces and record types. Give each possible
    answer a distinct label within its own observation. Labels may be reused
    across observations. This existence argument uses classical choice. -/
theorem capacity_iff (see : H → V) (aim : H → D) (R : Type) :
    (∃ keep : H → R, Enough see aim keep) ↔
      ∀ v, ∃ label : Possible see aim v → R, Function.Injective label := by
  constructor
  · rintro ⟨keep, good⟩ v
    let pick (d : Possible see aim v) := Classical.choose d.property
    have spec (d : Possible see aim v) :
        see (pick d) = v ∧ aim (pick d) = d.val := Classical.choose_spec d.property
    refine ⟨fun d => keep (pick d), ?_⟩
    intro a b eq
    have visible := (spec a).1.trans (spec b).1.symm
    have same := (enough_iff _ _ _).mp good (pick a) (pick b) visible eq
    exact Subtype.ext ((spec a).2.symm.trans (same.trans (spec b).2))
  · intro labels
    let tag (v : V) := Classical.choose (labels v)
    let code (x : H) (v : V) (hv : see x = v) :=
      tag v ⟨aim x, x, hv, rfl⟩
    have move (x : H) (v : V) (hv : see x = v) :
        code x v hv = code x (see x) rfl := by
      cases hv
      rfl
    refine ⟨fun x => code x (see x) rfl, (enough_iff _ _ _).mpr ?_⟩
    intro x y hv he
    have eq : code x (see x) rfl = code y (see x) hv.symm :=
      he.trans (move y (see x) hv.symm).symm
    have inj : Function.Injective (tag (see x)) := Classical.choose_spec (labels (see x))
    exact congrArg (fun d : Possible see aim (see x) => d.val) (inj eq)

/-- At the bare point the record must distinguish the whole direction set. -/
theorem center_iff (keep : D → C) :
    Enough center (fun d => d) keep ↔ Function.Injective keep := by
  rw [enough_iff]
  exact ⟨fun ok {_ _} eq => ok _ _ rfl eq, fun inj _ _ _ eq => inj eq⟩

/-- The direction itself suffices even if the history contains much more. -/
theorem carry_heading (aim : H → D) : Enough center aim aim :=
  ⟨fun _ d => some d, fun _ => rfl⟩

/-- One slot is a fixed message, hence zero bits. -/
theorem no_extra (see : H → V) (resume : V → D) :
    Fits see (fun h => resume (see h)) 1 :=
  ⟨fun _ => 0, fun v _ => some (resume v), fun _ => rfl⟩

-- The finite counting step, proved here to keep this file self-contained.
-- Delete one occupied slot, shifting every higher label down by one.
private def dropSlot {m : Nat} (p x : Fin (m+1)) (hx : x.val ≠ p.val) : Fin m :=
  ⟨if x.val < p.val then x.val else x.val - 1, by split <;> omega⟩

private theorem drop_inj {m : Nat} {p x y : Fin (m+1)}
    {hx : x.val ≠ p.val} {hy : y.val ≠ p.val}
    (e : dropSlot p x hx = dropSlot p y hy) : x = y := by
  have h := congrArg Fin.val e
  dsimp [dropSlot] at h
  apply Fin.ext
  split at h <;> split at h <;> omega

private theorem count {n m : Nat} (f : Fin n → Fin m)
    (inj : Function.Injective f) : n ≤ m := by
  induction n generalizing m with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases m with
    | zero => exact Fin.elim0 (f ⟨n, Nat.lt_succ_self n⟩)
    | succ m =>
      let up (i : Fin n) : Fin (n+1) := ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      let last : Fin (n+1) := ⟨n, Nat.lt_succ_self n⟩
      have avoid (i : Fin n) : (f (up i)).val ≠ (f last).val := by
        intro e
        have eq := congrArg Fin.val (inj (show f (up i) = f last from Fin.ext e))
        change i.val = n at eq
        omega
      apply Nat.succ_le_succ
      apply ih (fun i => dropSlot (f last) (f (up i)) (avoid i))
      intro i j eq
      exact Fin.ext (congrArg (@Fin.val (n+1)) (inj (drop_inj eq)))

/-- N different required exits at one visible state force N different records. -/
theorem lower {see : H → V} {aim : H → D} {n k : Nat}
    (sample : Fin n → H) (same : ∀ i j, see (sample i) = see (sample j))
    (apart : Function.Injective (fun i => aim (sample i)))
    (ok : Fits see aim k) : n ≤ k := by
  obtain ⟨keep, good⟩ := ok
  apply count (fun i => keep (sample i))
  intro i j eq
  exact apart ((enough_iff _ _ _).mp good _ _ (same i j) eq)

/-- Exact capacity at a bare point. This includes unused codes and n = 0. -/
theorem finite_iff (n k : Nat) :
    Fits center (fun d : Fin n => d) k ↔ n ≤ k := by
  constructor
  · exact lower (fun i : Fin n => i) (fun _ _ => rfl) (fun {_ _} eq => eq)
  · intro le
    refine ⟨fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt le⟩,
      fun _ j => if e : j.val < n then some ⟨j.val, e⟩ else none, ?_⟩
    intro i
    exact dite_eq_left i.isLt

theorem bits_iff (n b : Nat) :
    Fits center (fun d : Fin n => d) (2^b) ↔ n ≤ 2^b := finite_iff n _

/- Choose a reference end on each line. A heading is the line together
   with the end toward which we travel. For the plane, lines can be
   labeled by a slope or a special vertical symbol. -/
abbrev Heading (L : Type) := L × Fin 2

variable {L : Type}

def opposite (h : Heading L) : Heading L :=
  (h.1, ⟨1 - h.2.val, by omega⟩)

/-- Approaching from the opposite ray and going straight recovers the heading. -/
theorem straight (h : Heading L) : opposite (opposite h) = h := by
  apply Prod.ext
  · rfl
  · apply Fin.ext
    dsimp [opposite]
    omega

theorem no_bounce (h : Heading L) : opposite h ≠ h := by
  intro eq
  have he := congrArg (fun a : Heading L => a.2.val) eq
  dsimp [opposite] at he
  omega

/-- We can read the incoming ray at any positive distance. No extra bit. -/
theorem incoming_ray_free (L : Type) :
    Fits (@opposite L) (fun d => d) 1 := by
  refine ⟨fun _ => 0, fun ray _ => some (opposite ray), ?_⟩
  intro d
  exact congrArg some (straight d)

/-- One shared line, two possible headings. One bit works for every line. -/
theorem line_iff (oneLine : L) (k : Nat) :
    Fits (fun d : Heading L => d.1) (fun d => d) k ↔ 2 ≤ k := by
  constructor
  · apply lower (fun i : Fin 2 => (oneLine, i)) (fun _ _ => rfl)
    intro i j e
    exact congrArg Prod.snd e
  · intro le
    refine ⟨fun d => ⟨d.2.val, Nat.lt_of_lt_of_le d.2.isLt le⟩,
      fun line i => if e : i.val < 2 then some (line, ⟨i.val, e⟩) else none, ?_⟩
    intro d
    exact dite_eq_left d.2.isLt

-- At the bare point each of n lines contributes two different headings.
def pack {n : Nat} (d : Heading (Fin n)) : Fin (2*n) :=
  ⟨2*d.1.val + d.2.val, by omega⟩

def unpack {n : Nat} (j : Fin (2*n)) : Heading (Fin n) :=
  (⟨j.val / 2, by omega⟩, ⟨j.val % 2, by omega⟩)

theorem pack_unpack {n : Nat} (j : Fin (2*n)) : pack (unpack j) = j := by
  apply Fin.ext
  dsimp [pack, unpack]
  omega

theorem unpack_pack {n : Nat} (d : Heading (Fin n)) : unpack (pack d) = d := by
  apply Prod.ext <;> apply Fin.ext <;> dsimp [pack, unpack] <;> omega

theorem bare_lines_iff (n k : Nat) :
    Fits center (fun d : Heading (Fin n) => d) k ↔ 2*n ≤ k := by
  constructor
  · apply lower (@unpack n) (fun _ _ => rfl)
    intro i j e
    exact (pack_unpack i).symm.trans ((congrArg pack e).trans (pack_unpack j))
  · intro le
    obtain ⟨keep, read, ok⟩ := (finite_iff (2*n) k).mpr le
    refine ⟨fun d => keep (pack d), fun v c => (read v c).map unpack, ?_⟩
    intro d
    exact (congrArg (Option.map (@unpack n)) (ok (pack d))).trans
      (congrArg some (unpack_pack d))

/-- Even just the headings with positive x and distinct natural slopes
    defeat every finite register. 'none' stands for the vertical line. -/
theorem all_slopes {S : Type} (slope : Nat → S) (distinct : Function.Injective slope)
    (k : Nat) : ¬ Fits center (fun d : Heading (Option S) => d) k := by
  intro ok
  let sample (i : Fin (k+1)) : Heading (Option S) := (some (slope i.val), 0)
  have inj : Function.Injective sample := by
    intro i j e
    exact Fin.ext (distinct (Option.some.inj (congrArg Prod.fst e)))
  have tooMany : k+1 ≤ k := lower sample (fun _ _ => rfl) inj ok
  omega

/-- Even a countable menu of records fails if the directions include a
    distinct heading per infinite bit stream. Any finite binary word can
    be stored as a natural number by prefixing a leading 1. -/
theorem no_countable_record (family : (Nat → Bool) → D)
    (distinct : Function.Injective family) :
    ¬ ∃ keep : D → Nat, Enough center (fun d => d) keep := by
  rintro ⟨keep, good⟩
  let index (s : Nat → Bool) := keep (family s)
  have inj : Function.Injective index := by
    intro a b eq
    exact distinct ((center_iff keep).mp good eq)
  obtain ⟨read, ok⟩ := (center_iff index).mpr inj
  let flip (i : Nat) (slot : Option (Nat → Bool)) :=
    match slot with
    | none => false
    | some s => !(s i)
  let escape (i : Nat) := flip i (read () i)
  let n := index escape
  have bad : escape n = !(escape n) := congrArg (flip n) (ok escape)
  have impossible (b : Bool) : b ≠ !b := by cases b <;> decide
  exact impossible _ bad

theorem seventeen_headings :
    Fits center (fun d : Fin 17 => d) (2^5) ∧
    ¬ Fits center (fun d : Fin 17 => d) (2^4) := by
  rw [bits_iff, bits_iff]
  decide

theorem seventeen_lines :
    Fits center (fun d : Heading (Fin 17) => d) (2^6) ∧
    ¬ Fits center (fun d : Heading (Fin 17) => d) (2^5) := by
  rw [bare_lines_iff, bare_lines_iff]
  decide

end ThroughZero
