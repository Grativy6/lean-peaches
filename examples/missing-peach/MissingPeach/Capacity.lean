import MissingPeach.Lists

/-!
# Sharp memory costs

The universe is Fin n. A summary is a function of the original collection alone,
with m possible values. The full survivor list is free side information. We count
summary values, not bits and not the size of the zero-error decoder.
-/

namespace MissingPeach
open History

variable {n m : Nat}

/-- Delete position `gap` from a finite ordered alphabet and close up the gap. -/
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

/-- A short pigeonhole proof in the Lean standard library. -/
private theorem fin_bound (f : Fin n → Fin m) (inj : Function.Injective f) : n ≤ m := by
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

/-- A detector needs exactly two possible tags if any label exists. -/
theorem detection_cost_iff (hn : 0 < n) (m : Nat) :
    (∃ tag : List (Fin n) → Fin m, Detects (observe tag) lost) ↔ 2 ≤ m := by
  constructor
  · rintro ⟨tag, d⟩
    let a : Fin n := ⟨0, hn⟩
    have ne : tag [a] ≠ tag [] :=
      (detects_iff_changes tag).mp d (dropHead a [] .nil (by simp)) rfl
    have nv : (tag [a]).val ≠ (tag []).val := fun e => ne (Fin.ext e)
    omega
  · intro hm
    let encode := fun b : Bool => if b then (⟨1, by omega⟩ : Fin m) else ⟨0, by omega⟩
    have inj : Function.Injective encode := by
      intro a b e
      cases a <;> cases b <;> simp_all [encode]
    refine ⟨fun xs => encode (parity xs), (detects_iff_changes _).mpr ?_⟩
    intro h yes eq
    exact (detects_iff_changes _).mp (parity_detects _) h yes (inj eq)

/-- Label i contributes i+1. Residue zero is reserved for an intact history. -/
def total : List (Fin n) → Nat
  | [] => 0
  | x :: xs => x.val + 1 + total xs

theorem total_append (xs ys : List (Fin n)) : total (xs ++ ys) = total xs + total ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [List.cons_append, total, ih, Nat.add_assoc]

def symbol : Option (Fin n) → Fin (n+1)
  | none => 0
  | some i => i.succ

def unsymbol (i : Fin (n+1)) : Option (Fin n) :=
  Fin.cases (motive := fun _ => Option (Fin n)) none some i

theorem unsymbol_symbol (a : Option (Fin n)) : unsymbol (symbol a) = a := by
  cases a <;> simp [symbol, unsymbol]

theorem symbol_unsymbol (a : Fin (n+1)) : symbol (unsymbol a) = a := by
  induction a using Fin.cases <;> simp [symbol, unsymbol]

def checksum (xs : List (Fin n)) : Fin (n+1) :=
  ⟨total xs % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- Use the cyclic difference, taking care with truncated natural subtraction. -/
def difference (original remaining : Fin (n+1)) : Fin (n+1) :=
  ⟨(original.val + (n+1) - remaining.val) % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

private theorem wrap_cancel (u b d : Nat) (hu : u < d) (hb : b < d) :
    ((u + b) % d + d - u) % d = b := by
  by_cases small : u + b < d
  · rw [Nat.mod_eq_of_lt small, show u + b + d - u = b + d by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt small),
        Nat.mod_eq_of_lt (show u + b - d < d by omega),
        show u + b - d + d - u = b by omega, Nat.mod_eq_of_lt hb]

theorem total_deletion (h : History (Fin n)) :
    total h.before = total h.after + (symbol h.lost).val := by
  cases e : h.lost <;> simp [before, after, e, total_append, total, symbol] <;> omega

/-- This decoder is executable. Its observation contains only survivors and the saved tag. -/
def identify (p : List (Fin n) × Fin (n+1)) : Option (Fin n) :=
  unsymbol (difference p.2 (checksum p.1))

theorem identify_correct (h : History (Fin n)) :
    identify (observe checksum h) = h.lost := by
  have diff : difference (checksum h.before) (checksum h.after) = symbol h.lost := by
    apply Fin.ext
    simp only [difference, checksum, Fin.val_mk, total_deletion]
    let s := total h.after
    let b := (symbol h.lost).val
    have hb : b < n+1 := (symbol h.lost).isLt
    have step : (s+b) % (n+1) = (s % (n+1) + b) % (n+1) :=
      (Nat.mod_add_mod _ _ _).symm
    change ((s+b) % (n+1) + (n+1) - s % (n+1)) % (n+1) = b
    rw [step]
    exact wrap_cancel _ _ _ (Nat.mod_lt _ (Nat.succ_pos _)) hb
  change unsymbol (difference (checksum h.before) (checksum h.after)) = h.lost
  rw [diff, unsymbol_symbol]

/-- All n+1 possibilities can produce the same empty survivor list. -/
private def emptyView (a : Option (Fin n)) : History (Fin n) :=
  ⟨[], [], a, .nil, by simp⟩

/-- Any working tag separates all n singleton inputs from one another and
from the empty input, regardless of how nonlinear or order-sensitive the tag is. -/
theorem identification_lower {tag : List (Fin n) → Fin m}
    (d : Identifies (observe tag) lost) : n + 1 ≤ m := by
  apply fin_bound (fun i : Fin (n+1) => tag (emptyView (unsymbol i)).before)
  intro i j e
  have same : observe tag (emptyView (unsymbol i)) =
      observe tag (emptyView (unsymbol j)) := Prod.ext rfl e
  have eq : unsymbol i = unsymbol j := (recovers_iff _ _).mp d _ _ same
  exact (symbol_unsymbol i).symm.trans ((congrArg symbol eq).trans (symbol_unsymbol j))

/-- **Sharp threshold.** Identifying the missing label or reporting no loss
needs exactly n+1 possible tag values. Larger alphabets can pad the checksum. -/
theorem identification_cost_iff (n m : Nat) :
    (∃ tag : List (Fin n) → Fin m, Identifies (observe tag) lost) ↔ n + 1 ≤ m := by
  constructor
  · rintro ⟨tag, d⟩
    exact identification_lower d
  · intro cap
    refine ⟨fun s => (checksum s).castLE cap, ?_⟩
    apply (recovers_iff _ _).mpr
    intro h k e
    have tags : checksum h.before = checksum k.before :=
      Fin.ext (congrArg (fun p => p.2.val) e)
    have same : observe checksum h = observe checksum k :=
      Prod.ext (show h.after = k.after from congrArg (fun p : List (Fin n) × Fin m => p.1) e) tags
    exact (identify_correct h).symm.trans ((congrArg identify same).trans (identify_correct k))

end MissingPeach
