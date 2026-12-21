import BalanceCell

/- A zero net transfer per clock cell is enough to stay invisible
   under every future observation of the two clocks separately in time.
   It need not preserve a joint observation across times. -/
noncomputable section
namespace SplitTree
open GapWord Masks Hidden Finset Pattern Flow

structure Split (n : ℕ) (s : Tree) : Prop where
  here : ∀ p : Word, p.length≠n → s p=0
  unit : ∀ p, s p = -1 ∨ s p=0 ∨ s p=1
  even : ∀ t r f, (∑ p ∈ fibre t r f, s p)=0

variable {n : ℕ} {s : Tree}

theorem arranged (odd : (n+2)%2=1) : Split n (BalanceCell.shift odd) :=
  ⟨fun p h => by simp [BalanceCell.shift,h], BalanceCell.small odd,BalanceCell.balanced odd⟩

theorem regroup (s : Tree) {t f : ℕ}
    (z : ∀ r, r≤t → (∑ p ∈ fibre t r f, s p)=0) :
    (∑ p ∈ byCount t f, s p)=0 := by
  have h : ∀ p ∈ byCount t f, last p ∈ range (t+1) := by
    intro p m
    exact mem_range.mpr (Nat.lt_succ_of_le ((in_range p).trans_eq ((by_count _ _ _).mp m).1))
  rw [← sum_fiberwise_of_maps_to h]
  apply sum_eq_zero
  intro r m
  have u : {p ∈ byCount t f | last p=r} = fibre t r f := by
    ext p
    simp only [mem_filter,by_count,member]
    tauto
  rw [u,z _ (Nat.le_of_lt_succ (mem_range.mp m))]

theorem locked (h : Split n s) (p : Word)
    (l : changes p=0 ∨ changes p=p.length) : s p = 0 := by
  let S := byCount p.length (changes p)
  have g : S.card=1 := by
    rw [show S=byCount p.length (changes p) from rfl,total_count]
    rcases l with e | e <;> simp [e]
  have v : p∈S := (by_count _ _ _).mpr ⟨rfl,rfl⟩
  have z : (∑ u ∈ S, s u)=0 := regroup s (fun r _ => h.even _ r _)
  obtain ⟨u,q⟩ := card_eq_one.mp g
  rw [q,mem_singleton] at v
  rw [q,sum_singleton] at z
  exact v.symm ▸ z

/-- At the next fork the sign reverses on one branch. One beat later,
    the change branch keeps that sign. The hold branch clears it.
    All subsequent descendants inherit the resulting sign. -/
def bias (n : ℕ) (s : Tree) : Tree
  | [] => 0
  | e::p =>
    (if p.length=n+1 ∧ e=false then 0 else bias n s p) +
    (if e then 1 else -1) * s p

theorem before (h : Split n s) (p : Word) (l : p.length ≤ n) : bias n s p=0 := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    rw [List.length_cons] at l
    simp [bias,h.here p (by omega),ih (by omega)]

theorem next (h : Split n s) {p : Word} (l : p.length=n) (e : Bool) :
    bias n s (e::p)=(if e then 1 else -1)*s p := by simp [bias,before h p l.le]

theorem small (h : Split n s) (p : Word) :
    bias n s p = -1 ∨ bias n s p=0 ∨ bias n s p=1 := by
  induction p with
  | nil => exact Or.inr (Or.inl rfl)
  | cons b p ih =>
    by_cases l : p.length=n
    · rw [next h l]
      rcases h.unit p with e|e|e <;> cases b <;> norm_num [e]
    simp only [bias,h.here p l,mul_zero,add_zero]
    split_ifs
    · exact Or.inr (Or.inl rfl)
    exact ih

theorem transport (n : ℕ) (s : Tree) (b : Bool) {S : Finset Word}
    {t : ℕ} (level : ∀ p ∈ S, p.length=t)
    (zero : ∑ p ∈ S, s p=0) (eq : ∑ p ∈ S, bias n s p=0) :
    (∑ u ∈ S.image (List.cons b), bias n s u)=0 := by
  rw [sum_image (injective b).injOn]
  simp only [bias,sum_add_distrib,← mul_sum,zero,mul_zero,add_zero]
  by_cases stop : t=n+1 ∧ b=false
  · exact sum_eq_zero fun p m => ite_eq_left ⟨(level p m).trans stop.1,stop.2⟩
  exact (sum_congr rfl fun p m => ite_eq_right (by rwa [level p m])).trans eq

theorem invisible (h : Split n s) (t r f : ℕ) (l : r≤t) :
    (∑ p ∈ fibre t r f, bias n s p)=0 := by
  induction t generalizing r f with
  | zero =>
    exact sum_eq_zero (fun p m => before h p (by rw [((member _ _ _ _).mp m).1];omega))
  | succ t ih =>
    rcases eq_or_lt_of_le l with e|e
    · subst r
      cases f with
      | zero =>
        have z := number (t+1) (t+1) 0 le_rfl
        rw [ways] at z
        rw [card_eq_zero.mp z,sum_empty]
      | succ f =>
        have z : ∑ p ∈ byCount t f, s p=0 := regroup _ (fun _ _ => h.even _ _ _)
        rw [moving]
        exact transport n s true (t:=t) (fun _ a => ((by_count _ _ _).mp a).1) z
          (regroup _ (fun r g => ih r f g))
    have g := Nat.le_of_lt_succ e
    rw [holding t _ _ g]
    exact transport n s false (t:=t) (fun _ a => ((member _ _ _ _).mp a).1)
      (h.even t r f) (ih _ _ g)

end SplitTree
