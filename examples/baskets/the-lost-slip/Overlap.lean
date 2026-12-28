import SecondPeak

namespace LostSlip
open RunNames LineItems BlindTables SecondPeak

def Near : Nat → Row → Row → Prop :=
fun k u v => someRow (fun p => someRow (fun q =>
  both (leN (total p) k) (both (leN (total q) k)
    (sameBag (unite u p) (unite v q)))))

def Trip : Nat → Row → Row → Row → Row → Prop :=
fun k u v w t => someN (fun a => someN (fun b =>
  both (leN (addN a b) k) (both (Near a u w) (Near b v t))))

def SameLaw : Prop :=
allN (fun k => allRows (fun u => allRows (fun v => implies (sameBag u v) (Near k u v))))

def ReverseLaw : Prop :=
allN (fun k => allRows (fun u => allRows (fun v => implies (Near k u v) (Near k v u))))

def EqualLaw : Prop :=
allRows (fun u => allRows (fun v => iffP (Near zero u v) (sameBag u v)))

def HigherLaw : Prop :=
allN (fun k => allN (fun d => allRows (fun u => allRows (fun v => implies (leN k d) (implies (Near k u v) (Near d u v))))))

def ComposeLaw : Prop :=
allN (fun k => allN (fun d => allRows (fun u => allRows (fun v => allRows (fun w => implies (Near k u v) (implies (Near d v w) (Near (addN k d) u w)))))))

def VisitLaw : Prop :=
allN (fun k => allRows (fun u => allRows (fun v => allN (fun x => implies (Near k u v) (leN (hits u x) (addN (hits v x) k))))))

def DoubleLaw : Prop :=
allN (fun k => allRows (fun u => allRows (fun v => allN (fun x => allN (fun y => implies (neN x y) (implies (Near k u v)
  (leN (addN (hits u x) (hits u y)) (addN (addN (hits v x) (hits v y)) k))))))))

def DropLaw : Prop :=
allN (fun k => allRows (fun u => allRows (fun v => allRows (fun r => allRows (fun s => allRows (fun t => implies (sameBag u (unite r s)) (implies (sameBag v (unite r t))
  (implies (Near k u v) (Near k s t)))))))))

def BackLaw : Prop :=
allN (fun k => allRows (fun u => allRows (fun v => allRows (fun w => allRows (fun t => implies (Trip k u v w t) (Trip k w t u v))))))

def RoundLaw : Prop :=
allN (fun k => allN (fun d => allRows (fun u => allRows (fun v => allRows (fun w => allRows (fun t => allRows (fun r => allRows (fun s => implies (Trip k u v w t) (implies (Trip d w t r s)
  (Trip (addN k d) u v r s))))))))))

theorem same_law : SameLaw := by
  intro k u v h
  exact ⟨[],[],Nat.zero_le _,Nat.zero_le _,List.Perm.append_right [] h⟩

theorem reverse_law : ReverseLaw := by
  rintro k u v ⟨p,q,l,r,h⟩
  exact ⟨q,p,r,l,List.Perm.symm h⟩

theorem equal_law : EqualLaw := by
  intro u v
  refine ⟨?_,same_law 0 u v⟩
  rintro ⟨p,q,l,r,h⟩
  change p.length ≤ 0 at l
  change q.length ≤ 0 at r
  change (u++p).Perm (v++q) at h
  simpa [sameBag,List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero l),
    List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero r)] using h

theorem higher_law : HigherLaw := by
  rintro k d u v hd ⟨p,q,l,r,h⟩
  exact ⟨p,q,Nat.le_trans l hd,Nat.le_trans r hd,h⟩

theorem offset {p q r s : Row} (e : sameBag (unite p r) (unite q s)) (x : Nat) :
    hits p x + hits r x = hits q x + hits s x := by
  change (p++r).Perm (q++s) at e
  simpa only [List.count_append,hits] using e.count_eq x

theorem compose_law : ComposeLaw := by
  rintro k d u v w ⟨p,q,l,r,h⟩ ⟨a,b,f,g,e⟩
  refine ⟨p++a,q++b,?_,?_,List.perm_iff_count.mpr ?_⟩
  · change (p++a).length≤k+d
    rw [List.length_append]
    exact Nat.add_le_add l f
  · change (q++b).length≤k+d
    rw [List.length_append]
    exact Nat.add_le_add r g
  intro x
  have m := offset h x
  have n := offset e x
  simp only [unite,List.count_append]
  unfold hits at m n
  omega

theorem visit_law : VisitLaw := by
  rintro k u v x ⟨p,q,_,r,h⟩
  have m := offset h x
  have b : hits q x ≤ k := Nat.le_trans List.count_le_length r
  change hits u x ≤ hits v x + k
  omega

theorem two_count (s : Row) (x y : Nat) (ne : x≠y) :
    hits s x + hits s y ≤ s.length := by
  unfold hits
  induction s with
  | nil => simp
  | cons a t ih =>
    simp only [List.count_cons,List.length_cons,beq_iff_eq]
    split <;> split <;> omega

theorem double_law : DoubleLaw := by
  rintro k u v x y ne ⟨p,q,_,r,h⟩
  have a := offset h x
  have b := offset h y
  have c := Nat.le_trans (two_count q x y ne) (show q.length ≤ k from r)
  change hits u x + hits u y ≤ hits v x + hits v y + k
  omega

theorem drop_law : DropLaw := by
  rintro k u v r s t g f ⟨p,q,l,b,h⟩
  refine ⟨p,q,l,b,List.perm_iff_count.mpr ?_⟩
  intro x
  have m := offset h x
  change u.Perm (r++s) at g
  change v.Perm (r++t) at f
  unfold hits at m
  rw [g.count_eq x,f.count_eq x,List.count_append,List.count_append] at m
  simp only [unite,List.count_append]
  omega

theorem back_law : BackLaw := by
  rintro k u v w t ⟨a,b,h,l,r⟩
  exact ⟨a,b,h,reverse_law _ _ _ l,reverse_law _ _ _ r⟩

theorem round_law : RoundLaw := by
  rintro k d u v w t r s ⟨a,b,h,f,g⟩ ⟨c,e,j,l,m⟩
  refine ⟨a+c,b+e,?_,compose_law _ _ _ _ _ f l,compose_law _ _ _ _ _ g m⟩
  change a+b ≤ k at h
  change c+e ≤ d at j
  change a+c+(b+e) ≤ k+d
  omega

end LostSlip
