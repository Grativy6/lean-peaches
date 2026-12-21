import Layer

/- Extend all selected allocations at once. On the quiet parent
   the neutral coefficient leaves its unequal split unchanged. -/
noncomputable section
namespace LiftPlan
open GapWord Pattern Masks Pairing Finset Bundle Layer Earned Flow Packets Hidden
variable {N D : ℕ} {w : Rates} {x : Word → ℝ} {u : Word}

def tree (w : Rates) (N : ℕ) (x : Word → ℝ) : Tree :=
  fun v => (1+delta (N+1) x v)*weight w v

theorem isolated (q : GapWord.last u=0) : group u={u} := by
  have zero : changes u=0 := by have := count_le u;omega
  have one : (group u).card=1 := by rw [Bundle.size,q,zero];rfl
  obtain ⟨v,e⟩ := card_eq_one.mp one
  have h := inside u
  rw [e,mem_singleton] at h
  rw [h] at e ⊢
  exact e

theorem neutral (h : balanced (N+1) x) (l : u.length=N+1) (q : GapWord.last u=0) :
    x u=1 := by
  have g := (h u l).2
  rw [isolated q,sum_singleton,card_singleton,Nat.cast_one] at g
  exact g

theorem keeps_all (a : optimal w 0 N D) (h : balanced (N+1) x) :
    keeps (tree w N x) w N D := by
  refine ⟨⟨fun v => mul_nonneg ?_ (paid a.1.1 v),?_,?_⟩,?_,?_⟩
  · rcases Layer.bound h v with e|e|e <;> rw [e] <;> norm_num
  · intro v
    simp only [tree,Layer.step h,Tilt.sign,ite_true,Bool.false_eq_true,ite_false]
    rw [cylinder a.1.1 v]
    by_cases l : v.length=N+1
    · rw [ite_eq_left l]
      by_cases q : GapWord.last v=0
      · rw [neutral h l q];ring
      have r := Nat.pos_of_ne_zero q
      have eq := mul_left_cancel₀ (price a).ne' ((child a l r false).trans (child a l r true).symm)
      rw [eq];ring
    rw [ite_eq_right l];ring
  · intro n r f le
    rw [← (canonical a.1.1).totals n r f le]
    have diff : (∑ v ∈ fibre n r f, delta (N+1) x v * weight w v)=0 := by
      calc
        _ = ∑ v ∈ fibre n r f, delta (N+1) x v * w n r := by
          refine sum_congr rfl fun v g => ?_
          obtain ⟨i,j,_⟩ := (member _ _ _ _).mp g
          rw [weight,i,j]
        _ = 0 := by rw [← sum_mul,Layer.invisible _ _ n r f le,zero_mul]
    simp only [tree,add_mul,one_mul,sum_add_distrib,diff,add_zero]
  · intro n
    obtain ⟨dp,c⟩ := Exchange.counted_all a n
    refine ⟨dp,fun v l => ?_⟩
    obtain ⟨m,t⟩ := c v l
    rw [tree,mul_left_comm,t]
    rcases Layer.bound h v with e|e|e
    · exact ⟨0,by rw [e];ring⟩
    · exact ⟨m,by rw [e];ring⟩
    exact ⟨2*m,by rw [e];push_cast;ring⟩
  intro v le
  simp [tree,untouched v le]

theorem old (a : optimal w 0 N D) (h : balanced (N+1) x) (l : u.length=N+1)
    (r : 0<GapWord.last u) : held (tree w N x) D u=x u := by
  rw [held,tree,Layer.step h,ite_eq_left l,untouched u l.le,mul_left_comm,child a l r]
  norm_num [Tilt.sign]

theorem new (a : optimal w 0 N D) (h : balanced (N+1) x) (l : u.length=N+1) :
    D * tree w N x (true::u)=2-x u := by
  have s : D * weight w (true::u)=1 := by
    rw [weight,GapWord.last,List.length_cons,l,Together.paid a]
  rw [tree,Layer.step h,ite_eq_left l,untouched u l.le,mul_left_comm,s]
  simp [Tilt.sign];ring

theorem tagged_all (a : optimal w 0 N D) (h : balanced (N+1) x)
    (c : ∀ u : Word, u.length=N+1 → bit (group u) x) :
    tagged (tree w N x) N D := by
  intro v l
  by_cases q : GapWord.last v=0
  · rw [isolated q]
    exact ⟨held (tree w N x) D v,0,by simp⟩
  obtain ⟨i,j,b⟩ := c v l
  refine ⟨i,j,fun u g => ?_⟩
  obtain ⟨len,r,_⟩ := belongs g
  rw [old a h (len.trans l) (by omega)]
  exact b u g

end LiftPlan
