import Partners

/- Redirect a whole pair of future branches toward a single choice of
   penultimate gap. Parents that cannot safely choose either given bit
   are filled first. Pad the smaller group just enough to balance. -/
noncomputable section
namespace BalanceCell
open Finset GapWord Masks
abbrev Block := Finset Word
abbrev Deal := Block × Block

/-- The first group must choose true, the second false. -/
structure Good (A B C : Block) (d : Deal) : Prop where
  plus : B ⊆ d.1
  minus : C ⊆ d.2
  inside : d.1 ⊆ A
  within : d.2 ⊆ A
  exclusive : Disjoint d.1 d.2
  equal : d.1.card=d.2.card
  exact_size : d.1.card=max B.card C.card

variable {A B C : Block}

theorem extend (b : B ⊆ A) (c : C ⊆ A) (e : Disjoint B C)
    (small : C.card≤B.card) (room : 2*B.card≤A.card) :
    ∃ d : Deal, Good A B C d := by
  have g : C ⊆ A \ B := fun u m =>
    mem_sdiff.mpr ⟨c m,fun v => disjoint_left.mp e v m⟩
  have h := card_sdiff_add_card_eq_card b
  obtain ⟨w,f,t,k⟩ := exists_subsuperset_card_eq g small (by omega)
  refine ⟨(B,w),Subset.rfl,f,b,fun _ a => (mem_sdiff.mp (t a)).1,
    disjoint_left.mpr ?_,k.symm,(max_eq_left small).symm⟩
  exact fun _ u v => (mem_sdiff.mp (t v)).2 u

theorem deal_iff :
    (∃ d : Deal, Good A B C d) ↔ B ⊆ A ∧ C ⊆ A ∧ Disjoint B C ∧
      2*B.card≤A.card ∧ 2*C.card≤A.card := by
  constructor
  · rintro ⟨d,p⟩
    have u : d.1 ∪ d.2 ⊆ A := union_subset p.inside p.within
    have l := card_le_card u
    rw [card_union_of_disjoint p.exclusive] at l
    have q := p.equal
    have m := card_le_card p.plus
    have n := card_le_card p.minus
    exact ⟨p.plus.trans p.inside,p.minus.trans p.within,
      p.exclusive.mono p.plus p.minus,by omega,by omega⟩
  rintro ⟨b,c,e,h,g⟩
  rcases le_total C.card B.card with k|k
  · exact extend b c e k h
  obtain ⟨d,f⟩ := extend c b e.symm k g
  exact ⟨(d.2,d.1),f.minus,f.plus,f.within,f.inside,f.exclusive.symm,
    f.equal.symm,f.equal.symm.trans (f.exact_size.trans (max_comm _ _))⟩

theorem arrange {n : ℕ} (odd : (n+2)%2=1) (r f : ℕ) :
    ∃ d, Good (fibre n r f) (Partners.blocked n r f false)
      (Partners.blocked n r f true) d :=
  deal_iff.mpr ⟨Partners.subset _ _ _ _,Partners.subset _ _ _ _,
    Partners.separate odd _ _,Partners.share odd _ _ _,Partners.share odd _ _ _⟩

variable {n : ℕ} (odd : (n+2)%2=1)

def plan (r f : ℕ) : Deal := Classical.choose (arrange odd r f)

theorem ready (r f : ℕ) :
    Good (fibre n r f) (Partners.blocked n r f false)
      (Partners.blocked n r f true) (plan odd r f) :=
  Classical.choose_spec (arrange odd r f)

def shift (p : Word) : ℝ :=
  if p.length=n then
    let d := plan odd (last p) (changes p)
    (if p∈d.1 then 1 else 0) - (if p∈d.2 then 1 else 0)
  else 0

theorem on_cell {p : Word} {r f : ℕ} (m : p∈fibre n r f) :
    shift odd p = (if p∈(plan odd r f).1 then 1 else 0) -
      (if p∈(plan odd r f).2 then 1 else 0) := by
  obtain ⟨a,b,c⟩ := (member _ _ _ _).mp m
  simp only [shift,a,ite_true,b,c]

theorem balanced (t r f : ℕ) : ∑ p ∈ fibre t r f, shift odd p=0 := by
  by_cases l : t=n
  · subst t
    have g := ready odd r f
    rw [sum_congr (s₂:=fibre n r f) rfl (fun _ h => on_cell odd h),sum_sub_distrib,
      sum_boole,sum_boole,filter_mem_eq_inter,filter_mem_eq_inter,
      inter_eq_right.mpr g.inside,inter_eq_right.mpr g.within,g.equal,sub_self]
  exact sum_eq_zero fun p m => by simp only [shift,((member _ _ _ _).mp m).1,ite_eq_right l]

theorem small (p : Word) : shift odd p = -1 ∨ shift odd p=0 ∨ shift odd p=1 := by
  unfold shift
  dsimp only
  split_ifs <;> norm_num

theorem refuse {p : Word} {e : Bool} (l : p.length=n) (d : Partners.repeated n e p) :
    shift odd p = if e then -1 else 1 := by
  have s := ready odd (last p) (changes p)
  have m := (member p n (last p) (changes p)).mpr ⟨l,rfl,rfl⟩
  rw [on_cell odd m]
  cases e
  · have h := s.plus (Partners.membership.mpr ⟨m,d⟩)
    have g := disjoint_left.mp s.exclusive h
    simp [h,g]
  have h := s.minus (Partners.membership.mpr ⟨m,d⟩)
  have g := disjoint_left.mp s.exclusive.symm h
  simp [h,g]

end BalanceCell
