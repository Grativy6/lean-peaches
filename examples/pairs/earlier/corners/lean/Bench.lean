import Std

/-! Every job has one stable truth under the agreed conditions.
    The error limits apply across the whole log. -/
namespace Peaches

structure Log (n : Nat) where
  yes : Fin n → Nat
  no : Fin n → Nat

def Total {n : Nat} (f : Fin n → Nat) : Nat := ((List.finRange n).map f).sum

def Fits {n : Nat} (a b : Nat) (s : Log n) (w : Fin n → Bool) : Prop :=
  Total (fun i => if w i then s.no i else 0) ≤ a ∧
  Total (fun i => if w i then 0 else s.yes i) ≤ b

def Able {n : Nat} (w : Fin n → Bool) : Prop := ∀ i, w i = true

theorem total_const (n k : Nat) : Total (n := n) (fun _ => k) = n * k := by
  simp [Total, List.map_const', List.sum_replicate_nat]

variable {n a b : Nat}

theorem total_mono {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) : Total f ≤ Total g := by
  unfold Total
  induction List.finRange n with
  | nil => exact Nat.le_refl _
  | cons i l ih => simpa only [List.map_cons, List.sum_cons] using Nat.add_le_add (h i) ih

theorem total_add (f g : Fin n → Nat) : Total (fun i => f i + g i) = Total f + Total g := by
  unfold Total
  induction List.finRange n with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem total_single (j : Fin n) (f : Fin n → Nat) :
    Total (fun i => if i = j then f i else 0) = f j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      simp [Total, List.finRange_succ, Function.comp_def, Fin.succ_ne_zero, List.map_const', List.sum_replicate_nat]
    | succ j =>
      simpa [Total, List.finRange_succ, Function.comp_def, Ne.symm (Fin.succ_ne_zero j)]
        using ih j (f ∘ Fin.succ)

theorem le_total (f : Fin n → Nat) (i : Fin n) : f i ≤ Total f := by
  have bound : Total (fun j => if j = i then f j else 0) ≤ Total f :=
    total_mono (by intro j; split <;> simp)
  rwa [total_single] at bound

variable {s : Log n}

theorem fits_all : Fits a b s (fun _ => true) ↔ Total s.no ≤ a := by
  simp [Fits, total_const]

theorem able_possible : (∃ w, Fits a b s w ∧ Able w) ↔ Total s.no ≤ a := by
  constructor
  · rintro ⟨w, fit, full⟩
    have eq : w = fun _ => true := funext full
    exact fits_all.mp (eq ▸ fit)
  · exact fun h => ⟨_, fits_all.mpr h, fun _ => rfl⟩

def exceptOne (j : Fin n) (i : Fin n) : Bool := decide (i ≠ j)

/-- Spend false passes on just one job. Its failures now need no excuse. -/
theorem rival {i : Fin n} (hn : Total s.no ≤ a) (hy : s.yes i ≤ b) :
    Fits a b s (exceptOne i) ∧ ¬ Able (exceptOne i) := by
  refine ⟨⟨Nat.le_trans (total_mono ?_) hn, ?_⟩, ?_⟩
  · intro j
    split <;> simp
  · have cost : (fun j => if exceptOne i j then 0 else s.yes j) =
          (fun j => if j = i then s.yes j else 0) := by
      funext j
      by_cases e : j = i <;> simp [exceptOne, e]
    rwa [cost, total_single]
  · intro all
    have := all i
    simp [exceptOne] at this

theorem two_worlds : ((∃ w, Fits a b s w ∧ Able w) ∧ (∃ w, Fits a b s w ∧ ¬ Able w)) ↔
    (Total s.no ≤ a ∧ ∃ i, s.yes i ≤ b) := by
  rw [able_possible]
  constructor
  · rintro ⟨ok, w, fit, fail⟩
    obtain ⟨i, weak⟩ := Classical.not_forall.mp fail
    have h := Nat.le_trans (le_total _ i) fit.2
    simp only [weak] at h
    exact ⟨ok, i, h⟩
  · rintro ⟨ok, i, little⟩
    exact ⟨ok, _, rival ok little⟩

end Peaches
