import PublicTrail

/- A common three-price sequence for every cell. Only the mark of
   the last paid question changes, based on the first answer. -/
noncomputable section
namespace SameFees
open Five ProbeTree Branching Skip

def paidLast : Test := ⟨last.mark,fine.fee,fine.nonneg⟩
def billPath : List ℝ := [middle.fee,first.fee,fine.fee]

def front : ProbeTree.Tree Cell :=
  .ask first (.ask fine (.leaf .fifteen) (.leaf .fifteen))
    (.ask fine (.leaf .big) (.leaf .small))
def rear : ProbeTree.Tree Cell :=
  .ask first (.ask paidLast (.leaf .sixteen) (.leaf .both))
    (.ask paidLast (.leaf .sixteen) (.leaf .both))
def reader := ProbeTree.Tree.ask middle front rear

variable {α : Type}
def bills : ProbeTree.Tree α → ℝ → List ℝ
  | .leaf _, _ => []
  | .ask p a b,x => p.fee :: ProbeTree.next p x (bills a x) (bills b x)

theorem total (t : ProbeTree.Tree α) (x : ℝ) : (bills t x).sum = fees t x := by
  induction t with
  | leaf => rfl
  | ask p a b L R =>
    simp only [bills,fees,List.sum_cons,ProbeTree.next]
    split
    · rw [R]
    · rw [L]

theorem flat (x : ℝ) : bills reader x = billPath := by
  simp [reader,front,rear,paidLast,billPath,bills,ProbeTree.next]

theorem price (x : ℝ) : fees reader x = 0.625084 := by
  rw [← total,flat]
  norm_num [billPath,middle,first,fine]

theorem expensive {x : ℝ} (h : clear last x) : clear paidLast x := by
  have p : last.fee ≤ paidLast.fee := by norm_num [last,paidLast,fine]
  exact h.trans (mul_le_mul_of_nonneg_right p (sq_nonneg _))

theorem sure {x : ℝ} {c : Cell} (h : region c x) :
    ok reader x ∧ eval reader x = c := by
  obtain ⟨⟨a,b⟩,⟨u,v⟩,⟨l,r⟩,s,t⟩ := Menus.all_tests h
  have j : bit paidLast x = decide (3 < Menus.index c) := s
  have k := expensive t
  simp only [reader,front,rear,ProbeTree.next,ok,eval,b,v,r,k,a,u,l,j]
  cases c <;> decide

theorem valid : certified cell reader := by
  intro m j x h
  obtain ⟨p,q⟩ := sure (within h)
  exact ⟨p,by linarith only [price x,bank_floor m],q⟩

theorem sufficient (q : Mask → Bool → α) (h : stable q) :
    ∃ t, certified q t ∧ ∀ x, bills t x = billPath := by
  have c := relabeled valid (decode q)
  have e : (fun m j => decode q (cell m j)) = q :=
    funext fun m => funext fun j => collapse h m j
  refine ⟨relabel (decode q) reader,?_,?_⟩
  · rwa [e] at c
  intro x
  simp [reader,front,rear,paidLast,relabel,bills,ProbeTree.next,billPath]

end SameFees
