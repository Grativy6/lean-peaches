import NeighboursOfClocks
namespace Window.Delay

-- Retaining the result of the rejection test can lose the row.
-- Conversely, omitting both of these rows loses the ability to
-- identify the winning panel from a record of successful tests.
def near : List Clock := [⟨19,18⟩,⟨37,36⟩,⟨61,60⟩]

theorem near_test :
    Checked 17 near ∧ ¬near.Perm three ∧
    ∀ n∈sampleRows, reject 17 n near=true ↔ (n≠142 ∧ n≠143) := by decide +kernel

theorem marker_needed (rows : List ℕ) (within : rows⊆sampleRows)
    (forces : ∀ cs : List Clock, cs.length=3 → Checked 17 cs →
       (∀ n∈rows, reject 17 n cs=true) → cs.Perm three) :
    142∈rows ∨ 143∈rows := by
  by_contra! missing
  apply near_test.2.1
  apply forces near rfl near_test.1
  intro n h
  exact (near_test.2.2 n (within h)).mpr
    ⟨fun e => missing.1 (e ▸ h),fun e => missing.2 (e ▸ h)⟩

theorem interchangeable {cs : List Clock} (ok : Checked 17 cs) :
    (reject 17 38 cs=true ∧ reject 17 47 cs=true ∧ reject 17 142 cs=true) ↔ reject 17 39 cs=true ∧ reject 17 47 cs=true ∧ reject 17 143 cs=true := by
  rw [(beside ok).1,(beside ok).2]

end Window.Delay
