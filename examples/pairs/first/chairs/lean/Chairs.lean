import RunNames
import Handoff

/- Comparing two *distinct* reports and checking one named change of mind. -/
namespace Chairs
open RunNames

def someN (p : Nat → Prop) := ∃ i, p i
def below (a b : Nat) := decide (a < b)
def subN (a b : Nat) := a - b
def fifteen := 15
def thirtyTwo := 32
def twin (n : Nat) (run : Nat → Nat) (i : Nat) :=
  (List.range n).any (fun j => decide (i ≠ j ∧ run i = run j))

def names (key : Nat → Nat) : Nat → List Nat
  | 0 => []
  | k+1 =>
    let prior := names key k
    if key k ∈ prior then prior else key k :: prior

def width (n : Nat) (key : Nat → Nat) := (names key n).length

def Seats : Nat → Nat → Prop :=
fun n slots =>
  someMap (fun tag => both (Fits n slots tag)
    (someCompare (fun allow => allN (fun i => allN (fun j =>
      implies (ltN i n) (implies (ltN j n)
        (eqB (allow (tag i) j) (sameN i j))))))))

def SeatLaw : Prop :=
allN (fun n => allN (fun slots =>
  iffP (Seats n slots) (leN n slots)))

def ChairLaw : Prop :=
both (deny (Seats seventeen (power four))) (Seats seventeen (power five))

def Other : Nat → (Nat → Nat) → (Nat → Nat) → Prop :=
fun n run tag =>
  someCompare (fun read => allN (fun i => allN (fun j =>
    implies (ltN i n) (implies (ltN j n) (implies (neN i j)
      (eqB (read (tag i) (tag j)) (sameN (run i) (run j))))))))

def TwinLaw : Prop :=
allN (fun n => allMap (fun run => allN (fun i =>
  iffP (eqB (twin n run i) lit)
    (someN (fun k => both (ltN k n) (both (neN i k) (eqN (run i) (run k))))))))

def Bucket : Nat → (Nat → Nat) → Nat → Nat :=
fun n run i => choose (twin n run i) (successor (run i)) zero

def BucketLaw : Prop :=
allN (fun n => allMap (fun run => allMap (fun tag =>
  iffP (Other n run tag) (Recover n (Bucket n run) tag))))

def Price : Nat → (Nat → Nat) → Nat → Prop :=
fun n run slots => someMap (fun tag => both (Fits n slots tag) (Other n run tag))

def Full : Nat → (Nat → Nat) → Nat → Prop :=
fun n run slots => someMap (fun tag => both (Fits n slots tag) (Recognize n run tag))

def WidthLaw : Prop :=
allN (fun n => allMap (fun key => allN (fun slots =>
  iffP (someMap (fun tag => both (Fits n slots tag) (Recover n key tag)))
    (leN (width n key) slots))))

def CostLaw : Prop :=
allN (fun n => allMap (fun run => allN (fun slots =>
  both (iffP (Price n run slots) (leN (width n (Bucket n run)) slots))
       (iffP (Full n run slots) (leN (width n run) slots)))))

def Demo : Nat → Nat :=
fun i => choose (below i seventeen) i (subN i seventeen)

def RosterLaw : Prop :=
allN (fun i =>
  both (implies (ltN i seventeen) (eqN (Demo i) i))
       (implies (ltN i fifteen) (eqN (Demo (addN seventeen i)) i)))

def SavingsLaw : Prop :=
both (Price thirtyTwo Demo (power four))
  (both (deny (Price thirtyTwo Demo fifteen))
    (both (deny (Full thirtyTwo Demo (power four)))
          (Full thirtyTwo Demo (power five))))

def AliasLimitLaw : Prop :=
both (Other two (fun i => i) (fun _i => zero))
  (deny (Recognize two (fun i => i) (fun _i => zero)))

def AppendAt : Nat → (Nat → Nat) → Nat → Nat → Nat :=
fun n f k i => choose (sameN i n) (f k) (f i)

def AddLabel : Nat → (Nat → Nat) → Nat → Nat → Nat :=
fun n tag fresh i => choose (sameN i n) fresh (tag i)

def Ready : Nat → (Nat → Nat) → (Nat → Nat) → Prop :=
fun n run tag => allN (fun k => implies (ltN k n)
  (someN (fun fresh => Other (successor n) (AppendAt n run k) (AddLabel n tag fresh))))

def ReturnLaw : Prop :=
allN (fun n => allMap (fun run => allMap (fun tag =>
  iffP (Ready n run tag) (Recover n run tag))))

def ReserveLaw : Prop :=
allN (fun n => allMap (fun run => allN (fun slots =>
  iffP (someMap (fun tag => both (Fits n slots tag) (Ready n run tag)))
    (leN (width n run) slots))))

theorem seat_law : SeatLaw := by
  intro n slots
  constructor
  · rintro ⟨tag, fit, read, ok⟩
    apply (capacity_law n slots).mp
    refine ⟨tag, fit, (label_law n tag).mpr ?_⟩
    intro i j hi hj same
    have a : read (tag i) j = decide (i = j) := ok i j hi hj
    have b : read (tag j) j = decide (j = j) := ok j j hj hj
    have e : tag i = tag j := same
    rw [e, b] at a
    exact of_decide_eq_true (p := i = j) (by simpa using a.symm)
  · intro h
    exact ⟨id, fun _ hi => Nat.lt_of_lt_of_le hi h, sameN, fun _ _ _ _ => rfl⟩

theorem chair_law : ChairLaw := by
  constructor
  · intro h
    exact (by decide : ¬ 17 ≤ 2^4) ((seat_law _ _).mp h)
  · exact (seat_law _ _).mpr (by decide : 17 ≤ 2^5)

/-- The same question in Handoff's bounded type. The original theorem is an input. -/
theorem original_capacity (n slots : Nat) :
    Seats n slots ↔ Chair.PrivateCapacity n slots :=
  (seat_law n slots).trans (Chair.label_price n slots).symm

theorem original_seventeen : ChairLaw := by
  exact ⟨fun h => Chair.seventeen_price.1 ((original_capacity _ _).mp h),
    (original_capacity _ _).mpr Chair.seventeen_price.2⟩

open Chair in
/-- The comparison really is the outcome of the original authenticated self-Yes. -/
theorem owner_query (n s r : Nat) (i j : Fin n) :
    (publishView (update (start s r i) (self (start s r i) j true))).status = Status.ready
      ↔ sameN i.val j.val = true := by
  by_cases h : i = j
  · subst j
    rw [owner_lifts]
    simp [sameN]
  · rw [another_yes _ _ _ _ h]
    simp [sameN, show i.val ≠ j.val from fun e => h (Fin.ext e)]

theorem twin_law : TwinLaw := by
  intro n run i
  simp [iffP, eqB, lit, twin, List.any_eq_true, someN, both, ltN, neN, eqN]

/-- If a run has a second report, that report is a legal distinguishing query. -/
theorem no_twin {n : Nat} {run tag : Nat → Nat} (h : Other n run tag)
    {i j : Nat} (hi : i < n) (hj : j < n) (same : tag i = tag j)
    (diff : run i ≠ run j) : twin n run i = false := by
  cases e : twin n run i with
  | false => rfl
  | true =>
    obtain ⟨k, hk, ik, eq⟩ := (twin_law n run i).mp e
    have jk : j ≠ k := fun bad => diff (bad.symm ▸ (show run i = run k from eq))
    obtain ⟨read, ok⟩ := h
    have a : read (tag i) (tag k) = decide (run i = run k) := ok i k hi hk ik
    have b : read (tag j) (tag k) = decide (run j = run k) := ok j k hj hk jk
    have equal : run i = run k := eq
    rw [same, b, decide_eq_true equal] at a
    exact False.elim (diff (equal.trans (of_decide_eq_true a).symm))

theorem bucket_law : BucketLaw := by
  intro n run tag
  constructor
  · intro h
    apply (recover_law _ _ _).mpr
    intro i j hi hj same
    by_cases e : run i = run j
    · by_cases ij : i = j
      · subst j; rfl
      have a : twin n run i = true := (twin_law _ _ _).mpr ⟨j,hj,ij,e⟩
      have b : twin n run j = true := (twin_law _ _ _).mpr ⟨i,hi,Ne.symm ij,e.symm⟩
      simp [eqN, Bucket, choose, a, b, e]
    · have a := no_twin h hi hj same e
      have b := no_twin h hj hi (Eq.symm same) (Ne.symm e)
      simp [eqN, Bucket, choose, a, b]
  · rintro ⟨restore, ok⟩
    refine ⟨fun x y => decide (restore x ≠ 0 ∧ restore x = restore y), ?_⟩
    intro i j hi hj ij
    have a : restore (tag i) = Bucket n run i := ok i hi
    have b : restore (tag j) = Bucket n run j := ok j hj
    change decide (restore (tag i) ≠ 0 ∧ restore (tag i) = restore (tag j)) =
      decide (run i = run j)
    rw [a, b]
    by_cases e : run i = run j
    · have x : twin n run i = true := (twin_law _ _ _).mpr ⟨j,hj,ij,e⟩
      have y : twin n run j = true := (twin_law _ _ _).mpr ⟨i,hi,Ne.symm ij,e.symm⟩
      simp [Bucket, choose, x, y, e, successor]
    · cases x : twin n run i <;> cases y : twin n run j <;>
        simp [Bucket, choose, x, y, zero, e, successor]

theorem names_spec (key : Nat → Nat) (n : Nat) :
    (names key n).Nodup ∧ ∀ x, x ∈ names key n ↔ ∃ i, i < n ∧ key i = x := by
  induction n with
  | zero => simp [names]
  | succ k ih =>
    constructor
    · simp only [names]
      split
      · exact ih.1
      · exact List.nodup_cons.mpr ⟨by assumption, ih.1⟩
    · intro x
      have mem : x ∈ names key (k+1) ↔ x = key k ∨ x ∈ names key k := by
        simp only [names]
        split
        · next hx => exact ⟨Or.inr, fun h => h.elim (fun eq => eq.symm ▸ hx) id⟩
        · exact List.mem_cons
      rw [mem, ih.2]
      constructor
      · rintro (e | ⟨i, hi, he⟩)
        · exact ⟨k, by omega, e.symm⟩
        · exact ⟨i, by omega, he⟩
      · rintro ⟨i, hi, he⟩
        by_cases h : i = k
        · subst i; exact Or.inl he.symm
        · exact Or.inr ⟨i, by omega, he⟩

theorem width_law : WidthLaw := by
  intro n key slots
  obtain ⟨unique, mem⟩ := names_spec key n
  constructor
  · rintro ⟨tag, fit, restore, ok⟩
    have sub : names key n ⊆ (List.range slots).map restore := by
      intro a ha
      obtain ⟨i, hi, he⟩ := (mem _).mp ha
      exact List.mem_map.mpr ⟨tag i, List.mem_range.mpr (fit i hi), (Eq.trans (ok i hi) he)⟩
    simpa [leN, width] using unique.length_le_of_subset sub
  · intro h
    have found (i : Nat) (hi : i < n) :
        (names key n).idxOf (key i) < (names key n).length :=
      List.idxOf_lt_length_iff.mpr ((mem _).mpr ⟨i,hi,rfl⟩)
    refine ⟨fun i => (names key n).idxOf (key i),
      fun i hi => Nat.lt_of_lt_of_le (found i hi) h, ?_⟩
    apply (recover_law _ _ _).mpr
    intro i j hi hj eq
    have same : (names key n).idxOf (key i) = (names key n).idxOf (key j) := eq
    have a := List.getElem_idxOf (found i hi)
    have b := List.getElem_idxOf (found j hj)
    have c : (names key n)[(names key n).idxOf (key j)]'(found j hj) = key i := by
      simpa only [same] using a
    exact c.symm.trans b

theorem cost_law : CostLaw := by
  intro n run slots
  constructor
  · change (∃ tag, Fits n slots tag ∧ Other n run tag) ↔ _
    simp only [show ∀ t, Other n run t ↔ Recover n (Bucket n run) t from bucket_law n run]
    exact width_law _ _ _
  · have agree (t : Nat → Nat) : Recognize n run t ↔ Recover n run t :=
      (recognize_law n run t).trans (recover_law n run t).symm
    change (∃ tag, Fits n slots tag ∧ Recognize n run tag) ↔ _
    simp only [agree]
    exact width_law _ _ _

/-- Even a new reader and an unbounded new label cannot separate two stale labels. -/
theorem return_law : ReturnLaw := by
  intro n run tag
  constructor
  · intro ready
    apply (recover_law _ _ _).mpr
    intro i j hi hj same
    obtain ⟨fresh, read, ok⟩ := ready i hi
    have hi' : i < n := hi
    have hj' : j < n := hj
    have a := ok i n (Nat.lt_succ_of_lt hi') (Nat.lt_succ_self n) (Nat.ne_of_lt hi')
    have b := ok j n (Nat.lt_succ_of_lt hj') (Nat.lt_succ_self n) (Nat.ne_of_lt hj')
    have eq : tag i = tag j := same
    simp [eqB, sameN, AppendAt, AddLabel, choose, Nat.ne_of_lt hi', eq] at a
    simp [eqB, sameN, AppendAt, AddLabel, choose, Nat.ne_of_lt hj', a] at b
    exact Eq.symm b
  · rintro ⟨restore, good⟩ k hk
    refine ⟨tag k, fun x y => sameN (restore x) (restore y), ?_⟩
    have restored (i : Nat) (hi : ltN i (successor n)) :
        restore (AddLabel n tag (tag k) i) = AppendAt n run k i := by
      by_cases e : i = n
      · simpa [e, AddLabel, AppendAt, choose, sameN, eqN] using good k hk
      · have h : i < n := by unfold ltN successor at hi; omega
        simpa [e, AddLabel, AppendAt, choose, sameN, eqN] using good i h
    intro i j hi hj _
    simp only [eqB, restored i hi, restored j hj]

theorem reserve_law : ReserveLaw := by
  intro n run slots
  change (∃ tag, Fits n slots tag ∧ Ready n run tag) ↔ _
  simp only [show ∀ t, Ready n run t ↔ Recover n run t from return_law n run]
  exact width_law _ _ _

theorem roster_law : RosterLaw := by
  intro i
  constructor
  · intro h
    simp [Demo, choose, below, eqN, show i < seventeen from h]
  · intro _
    simp [Demo, choose, below, addN, seventeen, subN, eqN, show ¬ 17 + i < 17 by omega]

theorem savings_law : SavingsLaw := by
  have a := (cost_law thirtyTwo Demo (power four))
  exact ⟨a.1.mpr (by decide : 16 ≤ 16),
    fun h => (by decide : ¬ 16 ≤ 15) ((cost_law _ _ _).1.mp h),
    fun h => (by decide : ¬ 17 ≤ 16) (a.2.mp h),
    (cost_law _ _ _).2.mpr (by decide : 17 ≤ 32)⟩

theorem alias_limit_law : AliasLimitLaw := by
  constructor
  · refine ⟨fun _ _ => false, ?_⟩
    intro i j _ _ h
    simp [eqB, sameN, show i ≠ j from h]
  · intro h
    have bad := (recognize_law _ _ _).mp h 0 1 (by decide : 0 < 2)
      (by decide : 1 < 2) rfl
    exact (by decide : 0 ≠ 1) bad

end Chairs
