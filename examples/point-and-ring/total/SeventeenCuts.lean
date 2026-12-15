import AllowanceReader

/-! The one place the split within a total changes this reader.
This is an index of tests. No inference of a physical counterexample. -/
namespace RingLab.Allowance

/-- For positive total within 400, eligible component caps are strictly below this. -/
def boundary (b d : ℕ) := (995499 - 150*b - d)^2 / (21747000*b)

theorem down {i j : ℕ} (b : ℕ) (h : i ≤ j) : boundary b j ≤ boundary b i :=
  Nat.div_le_div_right (Nat.pow_le_pow_left (Nat.sub_le_sub_left h _) 2)

def splits : List ℕ := (List.range 401).filter
  (fun b => boundary b 0 != boundary b (b/2))

/-- (weighted total, first turn allowance changing the first rejected cap). -/
def cuts : List (ℕ × ℕ) := [
    (11,5), (44,2), (58,15), (121,9), (133,58), (137,60),
    (159,67), (163,16), (179,71), (225,89), (247,51), (284,65),
    (297,34), (307,79), (320,21), (355,7), (385,134)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
theorem exact_splits :
    splits = cuts.map Prod.fst := by decide +kernel

theorem count : splits.length = 17 := by rw [exact_splits]; decide

def valid (row : ℕ × ℕ) : Bool :=
  let b := row.1
  let c := row.2
  decide (0 < c ∧ 2*c ≤ b ∧ b ≤ 400 ∧
    boundary b (c-1) = boundary b 0 ∧
    boundary b c + 1 = boundary b 0 ∧
    boundary b c = boundary b (b/2) ∧ 1 < boundary b c)

theorem valid_rows : cuts.all valid = true := by decide +kernel

theorem switch {b c : ℕ} (h : (b,c) ∈ cuts) :
    0 < c ∧ 2*c ≤ b ∧ b ≤ 400 ∧
    boundary b (c-1) = boundary b 0 ∧
    boundary b c + 1 = boundary b 0 ∧
    boundary b c = boundary b (b/2) ∧ 1 < boundary b c := by
  have good := List.all_eq_true.mp valid_rows (b,c) h
  exact of_decide_eq_true good

theorem split_iff (b : ℕ) (hb : b ≤ 400) :
    boundary b 0 ≠ boundary b (b/2) ↔ ∃ c, (b,c) ∈ cuts := by
  have a : b ∈ splits ↔ boundary b 0 ≠ boundary b (b/2) := by
    simp [splits,show b < 401 by omega]
  rw [← a,exact_splits,List.mem_map]
  constructor
  · rintro ⟨⟨r,c⟩,h,e⟩
    change r=b at e
    exact ⟨c,e ▸ h⟩
  · rintro ⟨c,h⟩
    exact ⟨(b,c),h,rfl⟩

def carry (b d : ℕ) : Bool := cuts.any (fun row => row.1 == b && decide (row.2 ≤ d))

theorem carry_iff (b d : ℕ) :
    carry b d = true ↔ ∃ c, (b,c) ∈ cuts ∧ c ≤ d := by
  simp only [carry,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨r,c⟩,h,e,l⟩
    change r=b at e
    subst r
    exact ⟨c,h,l⟩
  · rintro ⟨c,h,l⟩
    exact ⟨(b,c),h,rfl,l⟩

theorem compress {b d : ℕ} (hb : b≤400) (hd : 2*d≤b) :
    boundary b d + (carry b d).toNat = boundary b 0 := by
  have top := down b (Nat.zero_le d)
  have low := down b (show d≤b/2 by omega)
  cases h : carry b d with
  | true =>
    obtain ⟨c,hc,cd⟩ := (carry_iff b d).mp h
    obtain ⟨_,_,_,_,cut,last,_⟩ := switch hc
    have m := down b cd
    rw [Bool.toNat_true]
    omega
  | false =>
    rw [Bool.toNat_false,add_zero]
    by_cases eq : boundary b 0 = boundary b (b/2)
    · omega
    obtain ⟨c,hc⟩ := (split_iff b hb).mp eq
    have nc : d < c := by
      by_contra! bad
      have he := (carry_iff b d).mpr ⟨c,hc,bad⟩
      simp [h] at he
    have bound := down b (show d ≤ c-1 by omega)
    have k := (switch hc).2.2.2.1
    omega

end RingLab.Allowance
