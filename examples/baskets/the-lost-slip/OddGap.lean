import PeelBack

namespace LostSlip
open RunNames LineItems BlindTables SecondPeak

def Balance : Nat → Row → Prop :=
fun m v => eqN (times two (hits v (times m four)))
  (addN (times two (hits v (times m (successor five)))) (hits v (times m three)))

def SmallLaw : Prop :=
allN (fun m => allRows (fun r => implies (RangeOK lit m r) (implies (leN (high r) four)
  (Balance m (Sheet lit m r)))))

def FlatCountLaw : Prop :=
allN (fun m => allRows (fun r => implies (RangeOK lit m r) (implies (leN (high r) two)
  (eqN (hits (Sheet lit m r) (times m two)) (times two (total r))))))

def UpperLaw : Prop :=
allN (fun m => allRows (fun r => allRows (fun t => implies (Contest lit m r t) (implies (ltN (high t) (high r))
    (implies (ltN two (high r)) (eqN (high r) four))))))

def RightLaw : Prop :=
allN (fun m => Ahead lit m)

def SecondBagLaw : Prop :=
allN (fun m => allRows (fun r => allRows (fun t => implies (RangeOK lit m r) (implies (RangeOK lit m t)
  (implies (eqN (Keep lit r) (Keep lit t))
    (implies (Near two (Sheet lit m r) (Sheet lit m t)) (sameBag r t)))))))

theorem low_strip (m a : Nat) (hm : 0<m) (lo : 2≤a) (hi : a≤4) :
    Balance m (Strip true m a) := by
  have n : m*2≠m*3 := Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left (by decide) hm)
  have p : m*2≠m*4 := Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left (by decide) hm)
  have q : m*2≠m*6 := Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left (by decide) hm)
  have f : m*3≠m*4 := Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left (by decide) hm)
  have g : m*3≠m*6 := Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left (by decide) hm)
  have h : m*4≠m*6 := Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left (by decide) hm)
  change 2*hits (Strip true m a) (m*4) = 2*hits (Strip true m a) (m*6)+hits (Strip true m a) (m*3)
  have s2 : Strip true m 2 = [m*2,m*2] := rfl
  have s3 : Strip true m 3 = [m*3,m*4,m*3] := rfl
  have s4 : Strip true m 4 = [m*4,m*6,m*6,m*4] := rfl
  have z : a=2 ∨ a=3 ∨ a=4 := by omega
  rcases z with rfl|rfl|rfl
  · simp [s2,hits,n,p,q]
  · simp [s3,hits,f,g,h,Ne.symm f]
  · simp [s4,hits,Ne.symm f,Ne.symm g,h,Ne.symm h]

theorem small_law : SmallLaw := by
  intro m r ok upper
  have u : ∀ y∈r, y≤4 := (maximum r _).mp upper
  clear upper
  induction r with
  | nil => rfl
  | cons a t ih =>
    have f := low_strip m a ok.1 (ok.2 _ List.mem_cons_self).1 (u _ List.mem_cons_self)
    have g := ih ⟨ok.1,fun b hb => ok.2 b (List.mem_cons_of_mem _ hb)⟩
      (fun b hb => u b (List.mem_cons_of_mem _ hb))
    unfold Balance eqN times two hits addN at f g ⊢
    rw [show Sheet lit m (a::t)=Strip true m a++Sheet lit m t from rfl]
    simp only [List.count_append]
    omega

theorem flat_count_law : FlatCountLaw := by
  intro m r ok upper
  have u : ∀ y∈r, y≤2 := (maximum r _).mp upper
  clear upper
  induction r with
  | nil => rfl
  | cons a t ih =>
    have f : 2≤a := (ok.2 _ List.mem_cons_self).1
    have g := ih ⟨ok.1,fun b hb => ok.2 b (List.mem_cons_of_mem _ hb)⟩
      (fun b hb => u b (List.mem_cons_of_mem _ hb))
    obtain rfl := Nat.le_antisymm (u _ List.mem_cons_self) f
    change hits (Sheet true m t) (m*2) = 2*t.length at g
    change hits (m*2::m*2::Sheet true m t) (m*2) = 2*(t.length+1)
    unfold hits at g ⊢
    simp only [List.count_cons,beq_self_eq_true,ite_true]
    omega

theorem summits {m c p : Nat} {r t : Row} (ok : Contest true m r t)
    (gt : high t<high r) (hc : 2≤c) (hp : p≤1) (e : high r=Span c p) :
    hits (Sheet true m t) (Crown m c p)=0 ∧
    1+p≤hits (Sheet true m r) (Crown m c p) ∧
    0<hits (Sheet true m t) (Shelf m c p) := by
  have hm : 0<m := ok.1.1
  have lt : Shelf m c p < Crown m c p := by
    have a := Nat.mul_le_mul hc (show 2≤c+p by omega)
    have b : Step m p<Crown m c p :=
      Nat.mul_lt_mul_of_pos_left (by change p+1<c*(c+p);omega) hm
    have f : 0<Step m p := Nat.mul_pos hm (Nat.succ_pos p)
    unfold Shelf minus
    omega
  have hr : 0<r.length := by cases r <;> simp [high] at * <;> omega
  have ar : Span c p∈r := e ▸ largest hr
  have none : hits (Sheet true m t) (Crown m c p)=0 := by
    apply never
    intro h
    obtain ⟨a,ha,z⟩ := List.mem_flatMap.mp (show _∈t.flatMap (Strip true m) from h)
    have b : a < Span c p := Nat.lt_of_le_of_lt ((maximum t _).mp (Nat.le_refl _) _ ha)
      (Nat.lt_of_lt_of_eq gt e)
    exact Nat.not_le_of_lt lt (short_law _ _ _ _ _ hm hc hp b z).1
  have f := account (q:=true) (m:=m) ar (Crown m c p)
  have g := account (q:=true) (m:=m) ar (Shelf m c p)
  obtain ⟨x,y⟩ := (block_law _ _ _ hm hc hp).2
  change hits _ _ = p+1 at x
  change hits _ _ = 2 at y
  have d := double_law _ _ _ _ _ (Nat.ne_of_lt lt) ok.2.2.2
  unfold lit at x y
  unfold leN addN two at d
  omega

theorem upper_law : UpperLaw := by
  intro m r t ok gt lo
  change high t<high r at gt
  change 2<high r at lo
  let c := (high r+1)/2
  let p := high r+1-2*c
  have hc : 2≤c := by unfold c;omega
  have hp : p≤1 := by unfold p c;omega
  have e : high r=Span c p := by unfold Span minus addN one p c;omega
  have s := (summits ok gt hc hp e).2.2
  obtain ⟨a,ha,z⟩ := List.mem_flatMap.mp
    (List.count_pos_iff.mp (show 0<(t.flatMap (Strip true m)).count (Shelf m c p) from s))
  have b := Nat.lt_of_le_of_lt ((maximum t _).mp (Nat.le_refl _) _ ha) (Nat.lt_of_lt_of_eq gt e)
  obtain ⟨x,y,_⟩ := (short_law m c p a _ ok.1.1 hc hp b z).2 rfl
  change c=2 at x
  change p=1 at y
  change high r=4
  rw [e,x,y]
  rfl

theorem right_law : RightLaw := by
  intro m r t ok gt
  change high t<high r at gt
  have hr : 0<r.length := by cases r <;> simp [high] at * <;> omega
  have lo : 2≤high r := (ok.1.2 _ (largest hr)).1
  by_cases e : high r=2
  · have shape : t=[] := by
      cases t with
      | nil => rfl
      | cons a u =>
        have l : 2≤a := (ok.2.1.2 _ List.mem_cons_self).1
        have z := (maximum (a::u) _).mp (Nat.le_refl _) a List.mem_cons_self
        omega
    subst t
    have p : r.length-2*(r.length/2)=0 := ok.2.2.1
    have f : hits (Sheet true m r) (m*2)=2*r.length :=
      flat_count_law m r ok.1 (Nat.le_of_eq e)
    have g : hits (Sheet true m r) (m*2)≤0+2 :=
      visit_law _ _ _ _ ok.2.2.2
    omega
  have top : high r=4 := upper_law _ _ _ ok gt (show 2<high r by omega)
  have h := summits (c:=2) (p:=1) ok gt (by decide) (by decide) top
  have a : hits (Sheet true m t) (m*6)=0 := h.1
  have b : 2≤hits (Sheet true m r) (m*6) := h.2.1
  have f := small_law _ _ ok.1 (Nat.le_of_eq top)
  have g := small_law _ _ ok.2.1 (show high t≤4 by omega)
  have hm : 0<m := ok.1.1
  have d := double_law _ _ _ _ _ (Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left
    (by decide : 4<6) hm)) ok.2.2.2
  have l := visit_law _ _ _ (m*3) (reverse_law _ _ _ ok.2.2.2)
  unfold Balance at f g
  simp only [leN,addN,times,successor,five,four,three,two,eqN,lit,show 5+1=6 from rfl] at f g d l
  omega

theorem second_bag_law : SecondBagLaw := by
  intro m r t h f g d
  exact tie_law _ _ _ _ (right_law _) ⟨h,f,g,d⟩

end LostSlip
