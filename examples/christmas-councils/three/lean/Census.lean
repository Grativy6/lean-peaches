import Triangle

/- Exhaustive binary tables. Sum once for each possible membership bit, in
   row order 00, 01, 10, 11. Each reviewer varies independently. -/
namespace Census

open Triangle
abbrev Table := Bool → Bool → Bool
def rel (p : Table) : Rel Bool := fun x y => p x y = true

def someBit (p : Bool → Bool) := p false || p true
def allBits (p : Bool → Bool) := p false && p true

theorem some_spec (p : Bool → Bool) : someBit p = true ↔ ∃ x, p x = true := by
  simp [someBit, Bool.exists_bool]
theorem all_spec (p : Bool → Bool) : allBits p = true ↔ ∀ x, p x = true := by
  simp [allBits, Bool.forall_bool]

def supported (p q : Table) := allBits fun y =>
  someBit (fun x => p x y) == someBit (q y)
def agrees (p q r : Table) :=
  someBit (fun x => someBit (p x)) && supported p q && supported q r && supported r p
def fits (p q r : Table) := someBit fun x => someBit fun y =>
  p x y && someBit (fun z => q y z && r z x)
def carries (p q r : Table) := allBits fun x => allBits fun y =>
  !(p x y) || someBit (fun z => q y z && r z x)

theorem same_true (a b : Bool) : (a == b) = true ↔ (a = true ↔ b = true) := by
  cases a <;> cases b <;> decide
theorem implies_true (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> decide

variable (p q r : Table)
theorem supported_spec : supported p q = true ↔ MatchAt Bool (rel p) (rel q) := by
  simp only [supported, all_spec, same_true, some_spec]
  rfl
theorem agrees_spec : agrees p q r = true ↔ Local Bool (rel p) (rel q) (rel r) := by
  simp only [agrees, Bool.and_eq_true, supported_spec, some_spec, and_assoc]
  rfl
theorem fits_spec : fits p q r = true ↔ Fits Bool (rel p) (rel q) (rel r) := by
  simp only [fits, some_spec, Bool.and_eq_true]
  constructor
  · rintro ⟨a,b,h,c,u,v⟩
    exact ⟨a,b,c,h,u,v⟩
  · rintro ⟨a,b,c,h,u,v⟩
    exact ⟨a,b,h,c,u,v⟩
theorem carries_spec : carries p q r = true ↔ Carries Bool (rel p) (rel q) (rel r) := by
  rw [Triangle.one_side]
  simp only [carries, all_spec, implies_true, some_spec, Bool.and_eq_true]
  rfl

/-- Each choice of four independent bits is exactly one table. -/
def table (a b c d : Bool) : Table :=
  fun x y => if x then (if y then d else c) else (if y then b else a)

theorem every_table (x y : Bool) :
    table (p false false) (p false true) (p true false) (p true true) x y = p x y := by
  cases x <;> cases y <;> rfl

theorem unique_table {a b c d i j k l : Bool}
    (h : ∀ x y, table a b c d x y = table i j k l x y) :
    a = i ∧ b = j ∧ c = k ∧ d = l :=
  ⟨h false false,h false true,h true false,h true true⟩

/-- The nested sum enumerates every table once, without symmetry reduction. -/
def sumBit (f : Bool → Nat) := f false + f true
def sumTables (f : Table → Nat) :=
  sumBit fun a => sumBit fun b => sumBit fun c => sumBit fun d =>
    f (table a b c d)
def count (t : Table → Table → Table → Bool) :=
  sumTables fun p => sumTables fun q => sumTables fun r => (t p q r).toNat
def blocked (p q r : Table) := agrees p q r && !fits p q r
def lossless (p q r : Table) :=
  agrees p q r && carries p q r && carries q r p && carries r p q

theorem blocked_spec : blocked p q r = true ↔
    Local Bool (rel p) (rel q) (rel r) ∧ ¬ Fits Bool (rel p) (rel q) (rel r) := by
  have neg (a : Bool) : (!a) = true ↔ ¬a = true := by cases a <;> decide
  simp only [blocked, Bool.and_eq_true, agrees_spec, neg, fits_spec]

theorem lossless_spec : lossless p q r = true ↔
    Local Bool (rel p) (rel q) (rel r) ∧
    Carries Bool (rel p) (rel q) (rel r) ∧
    Carries Bool (rel q) (rel r) (rel p) ∧
    Carries Bool (rel r) (rel p) (rel q) := by
  simp only [lossless, Bool.and_eq_true, agrees_spec, carries_spec, and_assoc]

set_option maxHeartbeats 3000000
theorem total : count (fun _ _ _ => true) = 4096 := by decide +kernel
theorem matching : count agrees = 405 := by decide +kernel
theorem impossible : count blocked = 4 := by decide +kernel
theorem preserved : count lossless = 165 := by decide +kernel

end Census
