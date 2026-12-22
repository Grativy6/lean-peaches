import FiveMarks

/-! # Before the loss limit is chosen
One rule, one natural number, no maximum shortage in the definition.
All positive counts can share the same observation at each survivor.
A fixed finite alphabet cannot do this.
-/
namespace ClosingTime.EveryBook.NoLimit

/-- Count from one at the lower edge of each block [2^e,2^(e+1)). -/
def code (a : Nat) := a - 2^a.log2 + 1

def width (x : Book) := code (x.getLast?.getD 0)
def base (x : Book) := x.length - width x
def special (x : Book) : Bool :=
  decide (width x ≤ x.length) &&
    (x.drop (base x)).all (fun a => decide (code a = width x))

theorem specs {x : Book} : special x = true ↔
    width x ≤ x.length ∧ ∀ a ∈ x.drop (base x), code a = width x := by
  simp [special, List.all_eq_true]

def stamp (x : Book) : Nat :=
  if special x then 2 * base x else 2 * x.length + 1

theorem size (x : Book) : stamp x ≤ 2*x.length + 1 := by
  unfold stamp base
  split <;> omega

theorem detects (d : Nat) : Detects d stamp := by
  apply detects_iff.mpr
  intro x y h neq eq
  unfold stamp at eq
  split at eq <;> split at eq
  · rename_i hx hy
    obtain ⟨hx, cx⟩ := specs.mp hx
    obtain ⟨hy, cy⟩ := specs.mp hy
    have e : base x = base y := by omega
    have len : 0 < (y.drop (base y)).length := by
      have p : 0 < width y := Nat.succ_pos _
      rw [List.length_drop]
      unfold base
      omega
    obtain ⟨a, mem⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos len)
    have mem' : a ∈ x.drop (base x) := by
      rw [e]
      exact (h.2.1.drop _).subset mem
    have w := (cx a mem').symm.trans (cy a mem)
    unfold base at e
    exact neq (h.2.1.eq_of_length (by omega)).symm
  · omega
  · omega
  · exact neq (h.2.1.eq_of_length (by omega)).symm

/-- k keys from k different blocks, all at the same offset. -/
def start (z : Book) (k : Nat) := (z.sum+k).log2 + 1
def key (k e : Nat) := 2^e + (k-1)
def extra (z : Book) (k : Nat) :=
  (List.range' (start z k) k).map (key k)

theorem key_inj (k : Nat) : Function.Injective (key k) := by
  intro a b eq
  have e := Nat.add_right_cancel eq
  simpa only [Nat.log2_two_pow] using congrArg Nat.log2 e

theorem fresh_code {z : Book} {k a : Nat} (pk : 0 < k) (mem : a ∈ extra z k) :
    z.sum < a ∧ code a = k := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp mem
  obtain ⟨i, _, eq⟩ := List.mem_range'.mp he
  have low : z.sum + k < 2^e := by
    have near : z.sum + k < 2^(start z k) := Nat.lt_log2_self
    rcases Nat.eq_or_lt_of_le (show start z k ≤ e by omega) with same | lt
    · rwa [← same]
    · exact Nat.lt_trans near (Nat.pow_lt_pow_right (by decide) lt)
  have l : (key k e).log2 = e := by
    unfold key
    rw [Nat.log2_eq_iff (by omega), Nat.pow_succ]
    omega
  unfold code
  rw [l]
  unfold key
  omega

/-- The saved mark does not even depend on the loss limit. -/
theorem all_positive (z : Book) (hz : z.Nodup) (k : Nat) (pk : 0 < k) :
    ∃ x, Possible k x z ∧ lost x z = k ∧ stamp x = 2*z.length := by
  have sizeK : (extra z k).length = k := by simp [extra]
  have nd : (extra z k).Nodup := by
    unfold extra List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun h eq => h (key_inj k eq)) (List.nodup_range' 1)
  have whole : (z ++ extra z k).Nodup := by
    refine List.nodup_append.mpr ⟨hz, nd, ?_⟩
    intro a ha b hb eq
    have := key_bound ha
    have := (fresh_code pk hb).1
    omega
  have ne := List.ne_nil_of_length_pos (show 0 < (extra z k).length by omega)
  have w : width (z ++ extra z k) = k := by
    unfold width
    rw [List.getLast?_append, List.getLast?_eq_getLast ne]
    exact (fresh_code pk (List.getLast_mem ne)).2
  have b : base (z ++ extra z k) = z.length := by simp [base, w, sizeK]
  have sp : special (z ++ extra z k) = true := by
    refine specs.mpr ⟨by simp [w, sizeK], ?_⟩
    rw [b, List.drop_left, w]
    exact fun _ mem => (fresh_code pk mem).2
  exact ⟨_, ⟨whole, List.sublist_append_left _ _, by simp [sizeK]⟩,
    by simp [lost, sizeK], by simp [stamp, sp, b]⟩

theorem any_limit (d : Nat) : Universal d stamp := by
  refine ⟨detects d, fun z hz => ⟨2*z.length, fun k pk bd => ?_⟩⟩
  obtain ⟨x, ⟨nx, sub, le⟩, l, e⟩ := all_positive z hz k pk
  exact ⟨x, ⟨nx, sub, by omega⟩, l, e⟩

theorem no_finite_rule {m : Nat} (tag : Book → Fin m) : ¬∀ d, Universal d tag :=
  fun h => no_finite_mark_for_all_bounds tag (fun d => (h d).1)

end ClosingTime.EveryBook.NoLimit
