import ClosingTime

/-!
# One Stamp for Every Book
Christopher D. Pang with Hearthline · Lean PEACHES

Use the *same* model and the same predicates as Closing Time. The order
of the quantifiers changes. Choose the stamp before the surviving book.
The shared reading may depend on the book. Nothing assumes that every
reading hides the loss count.
-/
namespace ClosingTime
namespace EveryBook
variable {d k m : Nat}

/-- Every valid survivor has at least one observation consistent with
all positive loss counts under the same fixed rule. -/
def Universal (d : Nat) {C : Type} (tag : Book → C) : Prop :=
  Detects d tag ∧ ∀ z : Book, z.Nodup → AllShortCounts d tag z

/-- Nearby natural numbers with the same residue coincide. -/
private theorem near {a b : Nat} (ab : a < b + m) (ba : b < a + m)
    (e : a % m = b % m) : a = b := by
  have aux : ∀ u v : Nat, u ≤ v → v < u + m → u % m = v % m → u = v := by
    intro u v le close eq
    let r := v-u
    have hr : r < m := by unfold r; omega
    have hr' : u+r = v := by unfold r; omega
    have hu : u % m < m := Nat.mod_lt _ (by omega)
    have step : (u%m + r) % m = u%m := by rw [Nat.mod_add_mod, hr', ← eq]
    by_cases lt : u%m + r < m
    · rw [Nat.mod_eq_of_lt lt] at step
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : u%m+r ≥ m),
        Nat.mod_eq_of_lt (by omega : u%m+r-m < m)] at step
      omega
  rcases Nat.le_total a b with h | h
  · exact aux _ _ h ba e
  · exact (aux _ _ h ab e.symm).symm

/-- The last ID proposes a suffix size. -/
def width (d : Nat) (x : Book) : Nat := (x.getLast?.getD 0) % d + 1

def base (d : Nat) (x : Book) : Nat := x.length - width d x

/-- Only a full suffix with matching ID residues gets a special stamp. -/
def special (d : Nat) (x : Book) : Bool :=
  decide (width d x ≤ x.length) &&
    (x.drop (base d x)).all (fun a => decide (a % d + 1 = width d x))

theorem is_special {x : Book} : special d x = true ↔
    width d x ≤ x.length ∧ ∀ a ∈ x.drop (base d x), a % d + 1 = width d x := by
  simp [special, List.all_eq_true]

theorem width_bounds (pos : 0 < d) (x : Book) : 1 ≤ width d x ∧ width d x ≤ d :=
  ⟨Nat.succ_pos _, Nat.mod_lt _ pos⟩

/-- S uses the first 2d values, O the remaining d+1. -/
def rule (d : Nat) (pos : 0 < d) (x : Book) : Fin (3*d+1) :=
  if special d x then
    ⟨base d x % (2*d), by have := Nat.mod_lt (base d x) (by omega : 0 < 2*d); omega⟩
  else
    ⟨2*d + x.length % (d+1), by
      have : x.length % (d+1) < d+1 := Nat.mod_lt _ (by omega)
      omega⟩

/-- When a deletion relates two special books with the same prefix
length, some surviving suffix ID must certify both widths. -/
theorem same_prefix {x y : Book} (sx : special d x = true) (sy : special d y = true)
    (sub : y.Sublist x) (same : base d x = base d y) : x = y := by
  obtain ⟨hx, cx⟩ := is_special.mp sx
  obtain ⟨hy, cy⟩ := is_special.mp sy
  have len : 0 < (y.drop (base d y)).length := by
    rw [List.length_drop]
    have p : 0 < width d y := Nat.succ_pos _
    unfold base
    omega
  obtain ⟨a, mem⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos len)
  have mem' : a ∈ x.drop (base d x) := by
    rw [same]
    exact (sub.drop _).subset mem
  have w := (cx a mem').symm.trans (cy a mem)
  unfold base at same
  exact (sub.eq_of_length (by omega)).symm

theorem detects (pos : 0 < d) : Detects d (rule d pos) := by
  apply detects_iff.mpr
  intro x y h neq eq
  have lo := h.2.1.length_le
  have hi := h.2.2
  have lim (z : Book) : base d z % (2*d) < 2*d := Nat.mod_lt _ (by omega)
  have val := congrArg Fin.val eq
  unfold rule at val
  split at val <;> split at val <;> simp only at val
  · rename_i sx sy
    have wx := width_bounds pos x
    have wy := width_bounds pos y
    apply neq
    apply same_prefix sx sy h.2.1
    apply near _ _ val <;> unfold base <;> omega
  · have := lim x
    omega
  · have := lim y
    omega
  · have e := Nat.add_left_cancel val
    exact neq (h.2.1.eq_of_length (near (by omega) (by omega) e.symm)).symm

/-- Only used to select fresh IDs, never by the stamping machine. -/
theorem key_bound {x : Book} {a : Nat} (mem : a ∈ x) : a ≤ x.sum := by
  induction x with
  | nil => simp at mem
  | cons b xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp mem with h | h
    · omega
    · have := ih h
      omega

/-- Append k distinct keys with common remainder k−1. -/
def extra (d k : Nat) (z : Book) : Book :=
  List.range' (k-1 + d * (z.sum+1)) k d

theorem extend_ok (pos : 0 < d) {z : Book} (hz : z.Nodup) (bd : k ≤ d) :
    Possible d (z ++ extra d k z) z ∧ lost (z ++ extra d k z) z = k := by
  refine ⟨⟨?_, List.sublist_append_left _ _, by simp [extra]; omega⟩, by simp [lost, extra]⟩
  refine List.nodup_append.mpr ⟨hz, List.nodup_range' d pos, ?_⟩
  intro a ha b hb
  obtain ⟨i, _, eq⟩ := List.mem_range'.mp hb
  have := key_bound ha
  have := Nat.le_mul_of_pos_left (z.sum+1) pos
  omega

theorem extra_code (pk : 0 < k) (bd : k ≤ d) {z : Book} {a : Nat}
    (mem : a ∈ extra d k z) : a % d + 1 = k := by
  obtain ⟨i, _, eq⟩ := List.mem_range'.mp mem
  rw [eq, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega : k-1 < d)]
  omega

theorem extra_special (pk : 0 < k) (bd : k ≤ d) (z : Book) :
    special d (z ++ extra d k z) = true ∧ base d (z ++ extra d k z) = z.length := by
  have size : (extra d k z).length = k := by simp [extra]
  have ne := List.ne_nil_of_length_pos (show 0 < (extra d k z).length by omega)
  have w : width d (z ++ extra d k z) = k := by
    unfold width
    rw [List.getLast?_append, List.getLast?_eq_getLast ne]
    exact extra_code pk bd (List.getLast_mem ne)
  have b : base d (z ++ extra d k z) = z.length := by simp [base, w, size]
  refine ⟨is_special.mpr ⟨by simp [w, size], ?_⟩, b⟩
  rw [b, List.drop_left, w]
  exact fun _ mem => extra_code pk bd mem

theorem one_rule (pos : 0 < d) : Universal d (rule d pos) := by
  refine ⟨detects pos, fun z hz =>
    ⟨⟨z.length % (2*d), by have := Nat.mod_lt z.length (by omega : 0 < 2*d); omega⟩, ?_⟩⟩
  intro k pk bd
  have stampFacts := extra_special pk bd z
  exact ⟨_, (extend_ok pos hz bd).1, (extend_ok pos hz bd).2,
    by simp [rule, stampFacts.1, stampFacts.2]⟩

end EveryBook
end ClosingTime
