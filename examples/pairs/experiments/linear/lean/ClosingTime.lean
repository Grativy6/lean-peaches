import Std

/-!
# Closing Time
Christopher D. Pang with Hearthline · Lean PEACHES

A book is a finite ordered list of genuine distinct sale IDs. Reprints have
already been collapsed to their originals. IDs need not be consecutive.
Any subsequence can survive, including the entire book. A trusted mark
is computed on the original and retained separately. The decoder sees the
surviving list and this mark, never a second copy of the original book.
-/

namespace ClosingTime

abbrev Book := List Nat

/-- A loss budget of d distinct sales. -/
def Possible (d : Nat) (original kept : Book) : Prop :=
  original.Nodup ∧ kept.Sublist original ∧ original.length ≤ kept.length + d

def lost (original kept : Book) : Nat := original.length - kept.length

variable {T : Type} {d m : Nat} {tag : Book → T}

def Detects (d : Nat) (tag : Book → T) : Prop :=
  ∃ read : Book → T → Bool, ∀ x y, Possible d x y →
    (read y (tag x) = true ↔ x = y)

def Counts (d : Nat) (tag : Book → T) : Prop :=
  ∃ read : Book → T → Nat, ∀ x y, Possible d x y → read y (tag x) = lost x y

theorem intact {x : Book} (hx : x.Nodup) (d : Nat) : Possible d x x :=
  ⟨hx, .refl _, by omega⟩

theorem zero_iff {x y : Book} (h : Possible d x y) : lost x y = 0 ↔ x = y := by
  unfold lost
  exact ⟨fun e => (h.2.1.eq_of_length_le (by omega)).symm, fun e => by simp [e]⟩

theorem counts_detects (h : Counts d tag) : Detects d tag := by
  obtain ⟨read, correct⟩ := h
  exact ⟨fun y a => decide (read y a = 0), fun x y hy => by
    simp only [decide_eq_true_eq, correct x y hy, zero_iff hy]⟩

/-- Compare the mark with what the survivors would have earned intact.
Every correct detector needs precisely these inequalities. -/
theorem detects_iff : Detects d tag ↔
    ∀ x y, Possible d x y → x ≠ y → tag x ≠ tag y := by
  classical
  constructor
  · rintro ⟨read, correct⟩ x y h ne same
    apply ne
    apply (correct x y h).mp
    rw [same]
    exact (correct y y (intact (h.2.1.nodup h.1) d)).mpr rfl
  · intro separate
    refine ⟨fun y a => decide (a = tag y), ?_⟩
    intro x y h
    rw [decide_eq_true_eq]
    exact ⟨fun e => Classical.byContradiction (fun ne => separate x y h ne e),
      fun e => congrArg tag e⟩

/-- The sum is a convenient upper bound on every key in a book. -/
private theorem below_sum {a : Nat} {xs : Book} (h : a ∈ xs) : a ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with e | more
    · omega
    · have := ih more
      omega

/-- Even at a particular book, any calculation on that book alone is
identical in an intact world and in a world with one missing sale. -/
theorem no_self_certificate (dpos : 0 < d) (view : Book → T) (y : Book) (hy : y.Nodup) :
    ∃ x z, Possible d x z ∧ x ≠ z ∧ z = y ∧ view z = view y ∧ lost x z = 1 := by
  have fresh : y.sum + 1 ∉ y := fun h => by have := below_sum h; omega
  refine ⟨(y.sum + 1) :: y, y,
    ⟨List.nodup_cons.mpr ⟨fresh, hy⟩, (List.Sublist.refl y).cons _, by simp; omega⟩,
    ?_, rfl, rfl, ?_⟩
  · intro eq
    have := congrArg List.length eq
    simp at this
  · simp [lost]

theorem book_alone_iff (view : Book → T) :
    (∃ read : T → Bool, ∀ x y, Possible d x y → (read (view y) = true ↔ x = y)) ↔
    d = 0 := by
  constructor
  · rintro ⟨read, correct⟩
    by_cases h : d = 0
    · exact h
    obtain ⟨x, z, ok, ne, _, same, _⟩ := no_self_certificate (by omega : 0 < d) view [] .nil
    exact (ne ((correct x z ok).mp (same ▸ (correct [] [] (intact .nil d)).mpr rfl))).elim
  · rintro rfl
    exact ⟨fun _ => true, fun x y h => ⟨fun _ => (h.2.1.eq_of_length_le h.2.2).symm,
      fun _ => rfl⟩⟩

/-! ## A closing dial with m positions -/

def dial (m : Nat) (pos : 0 < m) (xs : Book) : Fin m :=
  ⟨xs.length % m, Nat.mod_lt _ pos⟩

def decode (ys : Book) (mark : Fin m) : Nat :=
  (mark.val + m - ys.length % m) % m

/-- Wraparound subtraction for natural numbers. -/
private theorem subtract_mod {u b : Nat} (hu : u < m) (hb : b < m) :
    ((u + b) % m + m - u) % m = b := by
  by_cases small : u + b < m
  · rw [Nat.mod_eq_of_lt small, show u + b + m - u = b + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt small),
        Nat.mod_eq_of_lt (show u + b - m < m by omega),
        show u + b - m + m - u = b by omega, Nat.mod_eq_of_lt hb]

/-- Without a loss bound the dial still returns the exact residue of the loss. -/
theorem dial_reading (pos : 0 < m) {x y : Book} (sub : y.Sublist x) :
    decode y (dial m pos x) = lost x y % m := by
  have h : x.length % m = (y.length % m + lost x y % m) % m := by
    rw [← Nat.add_mod, show y.length + lost x y = x.length by
      unfold lost
      have := sub.length_le
      omega]
  unfold decode dial
  simp only [h]
  exact subtract_mod (Nat.mod_lt _ pos) (Nat.mod_lt _ pos)

theorem dial_counts (pos : 0 < m) (bound : d < m) : Counts d (dial m pos) := by
  refine ⟨decode, fun x y h => ?_⟩
  rw [dial_reading pos h.2.1]
  exact Nat.mod_eq_of_lt (by unfold lost; have := h.2.2; omega)

/-! ## A lower bound for every mark, including order-sensitive ones.
The finite pigeonhole argument follows the Std proof in The Missing Peach.
-/

private def squeeze (gap y : Fin (m+1)) (hy : y ≠ gap) : Fin m :=
  ⟨if y.val < gap.val then y.val else y.val - 1, by
    have ne : y.val ≠ gap.val := fun e => hy (Fin.ext e)
    split <;> omega⟩

private theorem squeeze_cancel (gap x y : Fin (m+1)) (hx : x ≠ gap) (hy : y ≠ gap)
    (he : squeeze gap x hx = squeeze gap y hy) : x = y := by
  have nx : x.val ≠ gap.val := fun e => hx (Fin.ext e)
  have ny : y.val ≠ gap.val := fun e => hy (Fin.ext e)
  have e := congrArg Fin.val he
  simp only [squeeze, Fin.val_mk] at e
  apply Fin.ext
  split at e <;> split at e <;> omega

private theorem fin_bound {n : Nat} (f : Fin n → Fin m) (inj : Function.Injective f) :
    n ≤ m := by
  induction n generalizing m with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases m with
    | zero => exact Fin.elim0 (f 0)
    | succ m =>
      have ne (i : Fin n) : f i.succ ≠ f 0 := fun he => Fin.succ_ne_zero i (inj he)
      let g := fun i : Fin n => squeeze (f 0) (f i.succ) (ne i)
      apply Nat.succ_le_succ
      apply ih g
      intro i j e
      exact Fin.succ_inj.mp (inj (squeeze_cancel (f 0) _ _ (ne i) (ne j) e))

private theorem onto {k : Nat} (f : Fin (k+1) → Fin (k+1)) (inj : Function.Injective f)
    (v : Fin (k+1)) : ∃ i, f i = v := by
  apply Classical.byContradiction
  intro miss
  have ne (i) : f i ≠ v := fun eq => miss ⟨i, eq⟩
  have impossible := fin_bound (fun i => squeeze v (f i) (ne i))
    (fun {i j} eq => inj (squeeze_cancel v _ _ (ne i) (ne j) eq))
  omega

theorem prefix_injective (ok : Detects d tag) :
    Function.Injective (fun i : Fin (d+1) => tag (List.range i.val)) := by
  have apart (i j : Fin (d+1)) (lt : i.val < j.val) :
      tag (List.range j.val) ≠ tag (List.range i.val) := by
    apply detects_iff.mp ok
    · exact ⟨List.nodup_range, List.range_sublist.mpr (by omega), by
        simp only [List.length_range]; omega⟩
    · intro eq
      have := congrArg List.length eq
      simp only [List.length_range] at this
      omega
  intro i j eq
  apply Fin.ext
  rcases Nat.lt_trichotomy i.val j.val with lt | e | gt
  · exact (apart i j lt eq.symm).elim
  · exact e
  · exact (apart j i gt eq).elim

theorem minimum (d m : Nat) :
    (∃ mark : Book → Fin m, Detects d mark) ↔ d + 1 ≤ m := by
  constructor
  · rintro ⟨mark, ok⟩
    exact fin_bound _ (prefix_injective ok)
  · intro room
    exact ⟨_, counts_detects (dial_counts (by omega : 0 < m) (by omega : d < m))⟩

theorem no_finite_mark_for_all_bounds (mark : Book → Fin m) :
    ¬ ∀ k, Detects k mark := fun h => by
  have := (minimum m m).mp ⟨mark, h m⟩
  omega

theorem dial_iff (pos : 0 < m) : Detects d (dial m pos) ↔ d < m :=
  ⟨fun ok => (minimum d m).mp ⟨_, ok⟩, fun bd => counts_detects (dial_counts pos bd)⟩

/-! ## Rigidity at minimum capacity

In a nested chain, any d+1 consecutive books use all d+1 marks.
The next book must reuse the oldest mark. A common fresh tail then
compares two completely unrelated books, even with conflicting orders.
-/

private theorem period {f : Nat → Fin (d+1)} {limit : Nat}
    (apart : ∀ i j, i < j → j ≤ limit → j ≤ i+d → f i ≠ f j)
    (n : Nat) (hn : n + (d+1) ≤ limit) : f (n + (d+1)) = f n := by
  let g : Fin (d+1) → Fin (d+1) := fun i => f (n + i.val)
  have inj : Function.Injective g := by
    intro i j eq
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val j.val with lt | e | gt
    · exact (apart (n+i.val) (n+j.val) (by omega) (by omega) (by omega) eq).elim
    · exact e
    · exact (apart (n+j.val) (n+i.val) (by omega) (by omega) (by omega) eq.symm).elim
  obtain ⟨i, eq⟩ := onto g inj (f (n+(d+1)))
  change f (n+i.val) = _ at eq
  by_cases z : i.val = 0
  · simpa [z] using eq.symm
  · exact (apart (n+i.val) (n+(d+1)) (by omega) hn (by omega) eq).elim

private theorem chain_mod {f : Nat → Fin (d+1)} {limit : Nat}
    (apart : ∀ i j, i < j → j ≤ limit → j ≤ i+d → f i ≠ f j)
    (n : Nat) (hn : n ≤ limit) : f n = f (n % (d+1)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n < d+1
    · rw [Nat.mod_eq_of_lt small]
    · have step := period apart (n-(d+1)) (by omega)
      rw [Nat.sub_add_cancel (by omega : d+1 ≤ n)] at step
      rw [step, Nat.mod_eq_sub_mod (by omega : n ≥ d+1)]
      exact ih _ (by omega) (by omega)

variable {paint : Book → Fin (d+1)}

private theorem chain_apart (ok : Detects d paint) (xs : Nat → Book) (limit : Nat)
    (lengths : ∀ i, i ≤ limit → (xs i).length = i)
    (nest : ∀ i j, i < j → j ≤ limit → (xs i).Sublist (xs j))
    (valid : ∀ i, i ≤ limit → (xs i).Nodup) :
    ∀ i j, i < j → j ≤ limit → j ≤ i + d → paint (xs i) ≠ paint (xs j) := by
  intro i j lt le gap same
  have hi := lengths i (by omega)
  have hj := lengths j le
  exact detects_iff.mp ok (xs j) (xs i)
    ⟨valid j le, nest i j lt le, by omega⟩
    (fun e => by rw [e] at hj; omega) same.symm

private theorem initial (ok : Detects d paint) (w : Book) (hw : w.Nodup) :
    paint w = paint (w.take (w.length % (d+1))) := by
  have a := chain_apart ok (fun n => w.take n) w.length
    (fun i hi => by simp [Nat.min_eq_left hi])
    (fun i j lt _ => by
      have t := List.take_sublist i (w.take j)
      rwa [List.take_take, Nat.min_eq_left (Nat.le_of_lt lt)] at t)
    (fun i _ => (List.take_sublist i w).nodup hw)
  simpa only [List.take_of_length_le (Nat.le_refl w.length)] using
    chain_mod (f := fun i => paint (w.take i)) a w.length (Nat.le_refl _)

private theorem terminal (ok : Detects d paint) (w : Book) (hw : w.Nodup) :
    paint w = paint (w.drop (w.length - w.length % (d+1))) := by
  have a := chain_apart ok (fun n => w.drop (w.length - n)) w.length
    (fun i hi => by simp only [List.length_drop]; omega)
    (fun i j lt le => by
      have t := List.drop_sublist (j-i) (w.drop (w.length-j))
      rwa [List.drop_drop, show w.length-j+(j-i) = w.length-i by omega] at t)
    (fun i _ => (List.drop_sublist _ w).nodup hw)
  simpa only [Nat.sub_self, List.drop_zero] using
    chain_mod (f := fun i => paint (w.drop (w.length-i))) a w.length (Nat.le_refl _)

/-- Appending d+1 fresh sales preserves the mark. Then trim this longer
book from the other end to read the very same mark from the fresh tail. -/
private theorem bridge (ok : Detects d paint) {x tail : Book}
    (h : (x ++ tail).Nodup) (size : tail.length = d+1) :
    paint x = paint (tail.drop (d+1 - x.length % (d+1))) := by
  have e := initial ok (x ++ tail) h
  have r := Nat.mod_le x.length (d+1)
  have lt : x.length % (d+1) < d+1 := Nat.mod_lt _ (by omega)
  rw [List.length_append, size, Nat.add_mod_right, List.take_append_of_le_length r] at e
  have t := terminal ok (x ++ tail) h
  rw [List.length_append, size, Nat.add_mod_right, List.drop_append,
      List.drop_eq_nil_of_le (show x.length ≤ x.length + (d+1) - x.length % (d+1) by omega), List.nil_append,
      show x.length+(d+1)-x.length%(d+1)-x.length = d+1-x.length%(d+1) by omega] at t
  exact (initial ok x ((List.nodup_append.mp h).1)).trans (e.symm.trans t)

private theorem fresh_tail {x : Book} (hx : x.Nodup) (n k : Nat) (large : x.sum < n) :
    (x ++ List.range' n k).Nodup := by
  refine List.nodup_append.mpr ⟨hx, List.nodup_range', ?_⟩
  intro a ha b hb
  have := below_sum ha
  obtain ⟨i, _, e⟩ := List.mem_range'.mp hb
  simp only [Nat.one_mul] at e
  omega

theorem same_residue (ok : Detects d paint) {x y : Book} (hx : x.Nodup) (hy : y.Nodup)
    (e : x.length % (d+1) = y.length % (d+1)) : paint x = paint y := by
  let n := x.sum + y.sum + 1
  have a := bridge ok (fresh_tail hx n (d+1) (by unfold n; omega)) (by simp)
  have b := bridge ok (fresh_tail hy n (d+1) (by unfold n; omega)) (by simp)
  rw [e] at a
  exact a.trans b.symm

/-- The unique optimal scheme up to renaming. No order-invariance,
streaming assumption, or algebraic form of the mark was imposed. -/
theorem rigidity_iff :
    Detects d paint ↔ ∃ rename : Fin (d+1) → Fin (d+1),
      Function.Injective rename ∧ (∀ v, ∃ i, rename i = v) ∧
      ∀ x : Book, x.Nodup → paint x = rename (dial (d+1) (by omega) x) := by
  constructor
  · intro h
    let f := fun i : Fin (d+1) => paint (List.range i.val)
    have inj : Function.Injective f := prefix_injective h
    refine ⟨f, inj, onto f inj, ?_⟩
    intro x hx
    apply same_residue h hx List.nodup_range
    simp [dial]
  · rintro ⟨f, inj, _, acts⟩
    apply detects_iff.mpr
    intro x y h ne eq
    rw [acts x h.1, acts y (h.2.1.nodup h.1)] at eq
    exact detects_iff.mp ((dial_iff (m := d+1) (by omega)).mpr (by omega : d < d+1))
      x y h ne (inj eq)

/-- A minimum-size detector necessarily recovers the exact loss count. -/
theorem minimum_counts (h : Detects d paint) : Counts d paint := by
  classical
  obtain ⟨f, inj, surj, acts⟩ := rigidity_iff.mp h
  let undo : Fin (d+1) → Fin (d+1) := fun v => Classical.choose (surj v)
  have inv (a : Fin (d+1)) : undo (f a) = a := inj (Classical.choose_spec (surj (f a)))
  refine ⟨fun y v => decode y (undo v), ?_⟩
  intro x y hy
  change decode y (undo (paint x)) = lost x y
  rw [acts x hy.1, inv, dial_reading _ hy.2.1, Nat.mod_eq_of_lt]
  unfold lost
  have := hy.2.2
  omega

/-- If all losses are possible, only an unlimited range of marks can work.
An exact total suffices and still does not name the missing IDs. -/
theorem exact_total (d : Nat) : Counts d (fun x => x.length) :=
  ⟨fun y n => n - y.length, fun _ _ _ => rfl⟩

/-- Two genuine books with different sales can have the very same optimal
mark and the same remaining book. -/
theorem cannot_name (h : Detects d paint) (pos : 0 < d) :
    ∃ x y z, Possible d x z ∧ Possible d y z ∧ x ≠ y ∧ paint x = paint y := by
  refine ⟨[0], [1], [], ?_, ?_, by decide, same_residue h (by decide) (by decide) rfl⟩
  · exact ⟨by decide, List.nil_sublist _, by simp; omega⟩
  · exact ⟨by decide, List.nil_sublist _, by simp; omega⟩

/-! ## One spare mark can hide a distinction

Nested alternative originals are always distinguishable. Two incomparable
ones can be assigned a shared spare mark without masking any admissible
deletion. This is ambiguity on a particular observation, not a guarantee of
secrecy across all short books.
-/

theorem nested_apart {x y z : Book} (h : Detects d tag)
    (hx : Possible d x z) (hy : Possible d y z) (sub : y.Sublist x) (ne : x ≠ y) :
    tag x ≠ tag y :=
  detects_iff.mp h x y ⟨hx.1, sub, by
    have := hx.2.2
    have := hy.2.1.length_le
    omega⟩ ne

def Antichain (family : Book → Prop) : Prop :=
  ∀ a b, family a → family b → a.Sublist b → a = b

noncomputable def stamp (d m : Nat) (room : d+2 ≤ m) (family : Book → Prop)
    (x : Book) : Fin m := by
  classical
  exact if family x then ⟨d+1, by omega⟩
    else ⟨x.length % (d+1), by
      have h : x.length % (d+1) < d+1 := Nat.mod_lt _ (by omega)
      omega⟩

theorem stamp_detects (room : d+2 ≤ m) {family : Book → Prop} (anti : Antichain family) :
    Detects d (stamp d m room family) := by
  apply detects_iff.mpr
  intro x y h ne eq
  have hx : x.length % (d+1) < d+1 := Nat.mod_lt _ (by omega)
  have hy : y.length % (d+1) < d+1 := Nat.mod_lt _ (by omega)
  have e := congrArg Fin.val eq
  unfold stamp at e
  split at e <;> split at e
  · rename_i a b
    exact ne (anti y x b a h.2.1).symm
  · simp only at e
    omega
  · simp only at e
    omega
  · have ok : Detects d (dial (d+1) (by omega)) := (dial_iff _).mpr (by omega)
    exact detects_iff.mp ok x y h ne (Fin.ext e)

theorem family_iff {z : Book} {family : Book → Prop}
    (fits : ∀ x, family x → Possible d x z) (room : d+2 ≤ m) :
    (∃ mark : Book → Fin m, Detects d mark ∧ ∃ v, ∀ x, family x → mark x = v) ↔
      Antichain family := by
  constructor
  · rintro ⟨_, ok, v, same⟩ x y hx hy sub
    apply Classical.byContradiction
    intro ne
    exact nested_apart ok (fits y hy) (fits x hx) sub (Ne.symm ne)
      ((same y hy).trans (same x hx).symm)
  · intro anti
    exact ⟨_, stamp_detects room anti, ⟨d+1, by omega⟩,
      fun x hx => by simp [stamp, hx]⟩

/-- A pair of distinct histories with common survivors can be left
indistinguishable by some valid detector iff neither contains the other.
One extra mark suffices whenever any amount of storage could do it. -/
theorem hide_pair_iff {x y z : Book} (hx : Possible d x z) (hy : Possible d y z)
    (diff : x ≠ y) :
    (∃ mark : Book → Fin (d+2), Detects d mark ∧ mark x = mark y) ↔
      ¬x.Sublist y ∧ ¬y.Sublist x := by
  constructor
  · rintro ⟨_, ok, same⟩
    exact ⟨fun sub => nested_apart ok hy hx sub (Ne.symm diff) same.symm,
      fun sub => nested_apart ok hx hy sub diff same⟩
  · rintro ⟨ab, ba⟩
    let F := fun a => a = x ∨ a = y
    have fits : ∀ a, F a → Possible d a z := by
      rintro _ (rfl | rfl) <;> assumption
    have anti : Antichain F := by
      rintro _ _ (rfl | rfl) (rfl | rfl) sub <;> first | rfl | contradiction
    obtain ⟨f, ok, v, same⟩ := (family_iff fits (Nat.le_refl _)).mpr anti
    exact ⟨f, ok, (same x (.inl rfl)).trans (same y (.inr rfl)).symm⟩

theorem at_most_one (h : Detects d tag) (bound : d ≤ 1) : Counts d tag := by
  obtain ⟨f, ok⟩ := h
  refine ⟨fun y v => if f y v then 0 else 1, ?_⟩
  intro x y hy
  have same := (ok x y hy).trans (zero_iff hy).symm
  have lim : lost x y ≤ 1 := by unfold lost; have := hy.2.2; omega
  change (if f y (tag x) then 0 else 1) = _
  split
  · rename_i pass
    exact (same.mp pass).symm
  · rename_i reject
    have nonzero := mt same.mpr reject
    omega

/-- The fourth stamp in the experiment. ID 0 stands for B. -/
def peach (x : Book) : Prop := x = [0] ∨ (x.length = 2 ∧ 0 ∉ x)

theorem peach_anti : Antichain peach := by
  rintro x y (rfl | ⟨hx,nx⟩) (rfl | ⟨hy,ny⟩) sub
  · rfl
  · exact (ny (sub.subset (by simp))).elim
  · have e := sub.length_le
    simp [hx] at e
  · exact sub.eq_of_length (hx.trans hy.symm)

/-- Both the book B and the book AC get the peach stamp. -/
theorem hidden_count_example (two : 2 ≤ d) (room : d+2 ≤ m) :
    Detects d (stamp d m room peach) ∧ ¬Counts d (stamp d m room peach) := by
  refine ⟨stamp_detects room peach_anti, ?_⟩
  rintro ⟨read, correct⟩
  have one := correct [0] [] ⟨by decide, List.nil_sublist _, by simp; omega⟩
  have pair := correct [1,2] [] ⟨by decide, List.nil_sublist _, by simp; omega⟩
  have same : stamp d m room peach [0] = stamp d m room peach [1,2] := by
    simp [stamp, peach]
  rw [same, pair] at one
  simp [lost] at one

/-- Sharp capacity threshold to always settle completeness but sometimes
leave the exact number lost unresolved. -/
theorem selective_forgetting_iff (d m : Nat) :
    (∃ mark : Book → Fin m, Detects d mark ∧ ¬Counts d mark) ↔
      2 ≤ d ∧ d+2 ≤ m := by
  constructor
  · rintro ⟨mark, ok, cannot⟩
    have cap := (minimum d m).mp ⟨mark, ok⟩
    constructor
    · exact Nat.le_of_not_lt fun lt => cannot (at_most_one ok (by omega))
    · by_cases tight : m = d+1
      · subst m
        exact (cannot (minimum_counts ok)).elim
      · omega
  · rintro ⟨two, room⟩
    exact ⟨_, hidden_count_example two room⟩

/-! ## A single reading compatible with every positive loss count -/

/-- Append k fresh IDs from the kth block of width d+1 above z.sum. -/
private def variant (z : Book) (d k : Nat) : Book :=
  z ++ List.range' (z.sum+1+(d+1)*k) k

private theorem variant_ok {z : Book} (hz : z.Nodup) {k : Nat} (bd : k ≤ d) :
    Possible d (variant z d k) z ∧ lost (variant z d k) z = k := by
  unfold variant
  exact ⟨⟨fresh_tail hz _ k (by omega), List.sublist_append_left _ _, by simp; omega⟩,
    by simp [lost]⟩

private theorem variant_anti {z : Book} {k l : Nat} (pos : 0 < k)
    (sub : (variant z d k).Sublist (variant z d l)) : k = l := by
  unfold variant at sub
  have e := sub.length_le
  simp only [List.length_append, List.length_range'] at e
  have first : z.sum+1+(d+1)*k ∈ z ++ List.range' (z.sum+1+(d+1)*k) k :=
    List.mem_append.mpr (Or.inr (List.mem_range'.mpr ⟨0, pos, by simp⟩))
  rcases List.mem_append.mp (sub.subset first) with h | h
  · have := below_sum h
    omega
  · obtain ⟨i, _, eq⟩ := List.mem_range'.mp h
    by_cases eqkl : k = l
    · exact eqkl
    · have lt := Nat.mul_lt_mul_of_pos_left (by omega : k < l) (by omega : 0 < d+1)
      omega

def AllShortCounts (d : Nat) (mark : Book → T) (z : Book) : Prop :=
  ∃ v, ∀ k, 0 < k → k ≤ d → ∃ x, Possible d x z ∧ lost x z = k ∧ mark x = v

/-- For any chosen survivor book, an extra mark can leave *every* positive
loss count possible together at one reading while detecting all losses
globally. The choice of z precedes the construction of the mark. -/
theorem all_short_counts_iff {z : Book} (hz : z.Nodup) (two : 2 ≤ d) :
    (∃ mark : Book → Fin m, Detects d mark ∧ AllShortCounts d mark z) ↔ d+2 ≤ m := by
  constructor
  · rintro ⟨mark, ok, v, many⟩
    have no : ¬Counts d mark := by
      rintro ⟨read, good⟩
      obtain ⟨a, ha, la, ea⟩ := many 1 (by omega) (by omega)
      obtain ⟨b, hb, lb, eb⟩ := many 2 (by omega) two
      have pa := good a z ha
      have pb := good b z hb
      rw [la, ea] at pa
      rw [lb, eb] at pb
      omega
    exact ((selective_forgetting_iff d m).mp ⟨mark, ok, no⟩).2
  · intro room
    let F := fun x => ∃ k, 0 < k ∧ k ≤ d ∧ x = variant z d k
    have anti : Antichain F := by
      rintro _ _ ⟨k, pk, _, rfl⟩ ⟨l, _, _, rfl⟩ sub
      exact congrArg (variant z d) (variant_anti pk sub)
    have fits : ∀ x, F x → Possible d x z := by
      rintro _ ⟨k, _, hk, rfl⟩
      exact (variant_ok hz hk).1
    obtain ⟨mark, ok, v, same⟩ := (family_iff fits room).mpr anti
    exact ⟨mark, ok, v, fun k pk hk =>
      ⟨_, (variant_ok hz hk).1, (variant_ok hz hk).2, same _ ⟨k, pk, hk, rfl⟩⟩⟩

end ClosingTime
