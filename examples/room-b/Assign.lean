import Packets

/- Lift a local integer plan to a complete tree at all times.
   Outside the chosen cell the split at the fork is unchanged. -/
noncomputable section
namespace Assign
open GapWord Pattern Flow Hidden Earned Pairing Bundle Masks Finset Packets
variable {μ : Tree} {w : Rates} {N D : ℕ} {z : Word} {y : Word → ℝ}

def edited (w : Rates) (z : Word) (y : Word → ℝ) : Tree :=
  fun u => (1+shift z y u)*weight w u

theorem report (a : optimal w 0 N D) (l : z.length=N+1) (r : 0<GapWord.last z)
    (ok : valid (group z) y) : Shows (edited w z y) w := by
  refine ⟨fun u => mul_nonneg ?_ (paid a.1.1 u),?_,?_⟩
  · rcases Bundle.range ok u with e|e|e <;> rw [e] <;> norm_num
  · intro u
    simp only [edited,step ok,Tilt.sign,ite_true,Bool.false_eq_true,ite_false]
    rw [cylinder a.1.1 u]
    by_cases e : u∈group z
    · have len := (belongs e).1.trans l
      have gt := r.trans_eq (belongs e).2.1.symm
      have eq := mul_left_cancel₀ (price a).ne' ((child a len gt false).trans
        (child a len gt true).symm)
      rw [eq];ring
    simp only [ite_eq_right e]
    ring
  intro n i f le
  rw [← (canonical a.1.1).totals n i f le]
  have diff : (∑ u ∈ fibre n i f, shift z y u * weight w u)=0 := by
    calc
      _ = ∑ u ∈ fibre n i f, shift z y u * w n i := by
        refine sum_congr rfl fun u h => ?_
        obtain ⟨v,g,_⟩ := (member _ _ _ _).mp h
        rw [weight,v,g]
      _ = 0 := by rw [← sum_mul,unseen z y n i f le,zero_mul]
  simp only [edited,add_mul,one_mul,sum_add_distrib,diff,add_zero]

theorem intact (a : optimal w 0 N D) (l : z.length=N+1) (r : 0<GapWord.last z)
    (ok : valid (group z) y) : keeps (edited w z y) w N D := by
  refine ⟨report a l r ok,fun n => ?_,?_⟩
  · obtain ⟨dp,c⟩ := Exchange.counted_all a n
    refine ⟨dp,fun u h => ?_⟩
    obtain ⟨m,v⟩ := c u h
    rw [edited,mul_left_comm,v]
    rcases Bundle.range ok u with e|e|e
    · exact ⟨0,by rw [e];ring⟩
    · exact ⟨m,by rw [e];ring⟩
    exact ⟨2*m,by rw [e];push_cast;ring⟩
  intro u bound
  simp [edited,past z y u (bound.trans_eq l.symm)]

theorem amount (a : optimal w 0 N D) (l : z.length=N+1) (r : 0<GapWord.last z)
    (ok : valid (group z) y) (u : Word) (e : u∈group z) :
    held (edited w z y) D u=y u := by
  have len := (belongs e).1.trans l
  have gt := r.trans_eq (belongs e).2.1.symm
  rw [held,edited,step ok,past z y u (belongs e).1.le,ite_eq_left e,
    mul_left_comm,child a len gt]
  norm_num [Tilt.sign]

theorem tag (a : optimal w 0 N D) (l : z.length=N+1) (r : 0<GapWord.last z)
    (ok : valid (group z) y) (b : bit (group z) y) : tagged (edited w z y) N D := by
  intro v len
  by_cases g : group v=group z
  · obtain ⟨c,d,q⟩ := b
    rw [g]
    refine ⟨c,d,fun u h => ?_⟩
    rw [amount a l r ok _ h]
    exact q u h
  refine ⟨held (weight w) D v,0,fun u e => .inl ?_⟩
  have out : u∉group z := fun h => g ((same e).symm.trans (same h))
  obtain ⟨i,j,_⟩ := belongs e
  rw [held,edited,step ok,past z y u (i.trans (len.trans l.symm)).le,ite_eq_right out,
    mul_zero,add_zero,add_zero,one_mul,held,weight,weight,GapWord.last,GapWord.last,
    List.length_cons,List.length_cons,i,j]

theorem edge (a : optimal w 0 N D) (l : z.length=N+1) (r : 0<GapWord.last z) (d : Bool) :
    (∃ μ, keeps μ w N D ∧ tagged μ N D ∧ μ (d::z)=0) ↔ Even (group z).card := by
  refine ⟨fun ⟨_,k,t,e⟩ => necessary a k t l r d e,fun e => ?_⟩
  obtain ⟨y,ok,b,cut⟩ := Pairing.split (inside z) e d
  have k := intact a l r ok
  refine ⟨_,k,tag a l r ok ⟨0,2,b⟩,?_⟩
  have v := (amount a l r ok _ (inside z)).trans cut
  unfold held at v
  have s := two a k l r
  rw [k.shown.fork z,mul_add] at s
  apply mul_left_cancel₀ (price a).ne'
  cases d <;> simp only [Bool.false_eq_true,ite_false,ite_true] at v <;> linarith only [s,v]

end Assign
