import Postage

namespace LostSlip
open RunNames LineItems BlindTables SecondPeak

def Score : Nat → Nat → Row → Nat :=
fun x y v => addN (hits v x) (hits v y)

def NearOne : Nat → Nat → Prop :=
fun x y => both (leN x (successor y)) (leN y (successor x))

def Tally : Nat → Nat → Row → Nat :=
fun m a v => Score (Crown m (ratio (successor a) two)
  (minus (successor a) (times two (ratio (successor a) two))))
  (Shelf m (ratio (successor a) two)
  (minus (successor a) (times two (ratio (successor a) two)))) v

def GroupSize : Nat → Nat :=
fun a => addN three (minus (successor a) (times two (ratio (successor a) two)))

def Estimate : Nat → Nat → Row → Nat → Nat :=
fun m a v paid => ratio (minus (successor (Tally m a v)) paid) (GroupSize a)

def ScoreLaw : Prop :=
allN (fun x => allN (fun y => allRows (fun v => allRows (fun w => implies (neN x y) (implies (Near one v w)
  (NearOne (Score x y v) (Score x y w)))))))

def PriceLaw : Prop :=
allN (fun m => allN (fun a => allRows (fun r => implies (RangeOK lit m r) (implies (leN five a) (implies (leN (high r) a)
  (eqN (Tally m a (Sheet lit m r)) (times (GroupSize a) (hits r a))))))))

def DivideLaw : Prop :=
allN (fun k => allN (fun b => allN (fun n => allN (fun x => implies (leN three k) (implies (NearOne (addN b (times k n)) x)
  (eqN (ratio (minus (successor x) b) k) n))))))

def CountLaw : Prop :=
allN (fun m => allN (fun a => allRows (fun r => allRows (fun s => allRows (fun v => implies (RangeOK lit m r) (implies (leN five a) (implies (leN (high r) a)
  (implies (Near one (unite s (Sheet lit m r)) v)
    (eqN (Estimate m a v (Tally m a s)) (hits r a))))))))))

theorem score_law : ScoreLaw := by
  intro x y v w ne h
  exact ⟨double_law _ _ _ _ _ ne h,double_law _ _ _ _ _ ne (reverse_law _ _ _ h)⟩

theorem index_form {a : Nat} (lo : 5≤a) :
    ∃ c p : Nat, c=(a+1)/2 ∧ p=a+1-2*c ∧ 3≤c ∧ p≤1 ∧ a=Span c p := by
  refine ⟨(a+1)/2,a+1-2*((a+1)/2),rfl,rfl,?_⟩
  unfold Span addN minus one
  omega

theorem separated {m c p : Nat} (hm : 0<m) (hc : 3≤c) (hp : p≤1) :
    Crown m c p ≠ Shelf m c p := by
  have pos := Nat.mul_pos hm (Nat.mul_pos (show 0<c by omega) (show 0<c+p by omega))
  have s : 0 < m*(p+1) := Nat.mul_pos hm (Nat.succ_pos p)
  change m*(c*(c+p))≠m*(c*(c+p))-m*(p+1)
  omega

theorem block_score (m c p b : Nat) (hm : 0<m) (hc : 3≤c) (hp : p≤1)
    (ub : b≤Span c p) :
    Score (Crown m c p) (Shelf m c p) (Strip true m b)=
      if b=Span c p then 3+p else 0 := by
  have c2 : 2≤c := by omega
  split
  · rename_i e
    subst b
    obtain ⟨u,v⟩ := (block_law m c p hm c2 hp).2
    unfold Score addN
    change hits (Strip true m (Span c p)) _ = p+1 at u
    change hits (Strip true m (Span c p)) _ = 2 at v
    rw [u,v]
    omega
  · rename_i ne
    have lower : ∀ x∈Strip true m b,x<Shelf m c p := by
      intro x hx
      obtain ⟨k,q⟩ := short_law m c p b x hm c2 hp (Nat.lt_of_le_of_ne ub ne) hx
      exact Nat.lt_of_le_of_ne k (fun e => Nat.ne_of_gt hc (q e).1)
    have z : Shelf m c p ≤ Crown m c p := Nat.sub_le _ _
    have t := never (s:=Strip true m b) (x:=Crown m c p)
      (fun h => Nat.not_lt_of_le z (lower _ h))
    have j := never (s:=Strip true m b) (x:=Shelf m c p)
      (fun h => Nat.lt_irrefl _ (lower _ h))
    unfold Score addN
    rw [t,j]

theorem add_score (x y : Nat) (u v : Row) :
    Score x y (u++v)=Score x y u+Score x y v := by
  simp only [Score,addN,hits,List.count_append]
  omega

theorem price_law : PriceLaw := by
  intro m a r ok lo hi
  obtain ⟨c,p,ce,pe,hc,hp,e⟩ := index_form lo
  have u := (maximum r a).mp hi
  change Score (Crown m ((a+1)/2) (a+1-2*((a+1)/2))) (Shelf m ((a+1)/2)
    (a+1-2*((a+1)/2))) (Sheet true m r)=(3+(a+1-2*((a+1)/2)))*hits r a
  rw [←ce,←pe]
  have hm : 0<m := ok.1
  clear ok hi
  induction r with
  | nil => exact (Nat.mul_zero _).symm
  | cons b t ih =>
    rw [show Sheet true m (b::t)=Strip true m b++Sheet true m t from rfl,add_score,
        ih (fun x h => u x (List.mem_cons_of_mem _ h)),
        block_score m c p b hm hc hp (Nat.le_trans (u _ List.mem_cons_self) (Nat.le_of_eq e))]
    rw [←e]
    simp only [hits,List.count_cons,beq_iff_eq]
    split
    · rw [Nat.mul_succ,Nat.add_comm]
    · rw [Nat.zero_add,Nat.add_zero]

theorem divide_law : DivideLaw := by
  rintro k b n x lo ⟨f,g⟩
  change 3≤k at lo
  change b+k*n≤x+1 at f
  change x≤b+k*n+1 at g
  change (x+1-b)/k=n
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm];omega
  · rw [Nat.succ_mul,Nat.mul_comm n k];omega

theorem count_law : CountLaw := by
  intro m a r s v ok lo hi h
  apply divide_law
  · exact Nat.le_add_right _ _
  rw [← show Tally m a (Sheet lit m r)=times (GroupSize a) (hits r a) from price_law _ _ _ ok lo hi]
  unfold Tally addN
  rw [←add_score]
  apply score_law _ _ _ _ _ h
  obtain ⟨c,p,ce,pe,hc,hp,_⟩ := index_form lo
  change Crown m ((a+1)/2) (a+1-2*((a+1)/2))≠Shelf m ((a+1)/2) (a+1-2*((a+1)/2))
  rw [←ce,←pe]
  exact separated ok.1 hc hp

end LostSlip
