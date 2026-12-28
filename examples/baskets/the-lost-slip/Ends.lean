import Overlap

namespace LostSlip
open RunNames LineItems BlindTables SecondPeak

def Rim : Nat → Nat → Row → Prop :=
fun m x u => both (leN two (hits u x))
  (both (leN two (hits u (minus m x)))
    (allN (fun z => implies (has z u)
      (both (leN x z) (leN z (minus m x))))))

def RepeatLaw : Prop :=
allN (fun m => allN (fun a => implies (SoundPart off m a)
 (both (leN two (hits (Strip off m a) (ratio m a)))
       (leN two (hits (Strip off m a) (minus m (ratio m a)))))))

def EndsLaw : Prop :=
allN (fun m => allRows (fun r => implies (RangeOK off m r) (implies (has (high r) r)
 (Rim m (ratio m (high r)) (Sheet off m r)))))

def NearScaleLaw : Prop :=
allRows (fun r => allRows (fun t => implies (RangeOK off (timesAll r) r)
 (implies (RangeOK off (timesAll t) t)
   (implies (Near one (Sheet off (timesAll r) r) (Sheet off (timesAll t) t))
     (eqN (timesAll r) (timesAll t))))))

theorem maximum (s : Row) (z : Nat) : high s ≤ z ↔ ∀ y∈s, y≤z := by
  unfold high
  induction s with
  | nil => simp
  | cons x r ih => simp [Nat.max_le,ih]

theorem largest {s : Row} (p : 0<s.length) : high s∈s := by
  induction s with
  | nil => simp at p
  | cons a t ih =>
    change max a (high t) ∈ a::t
    rw [Nat.max_def]
    split
    · cases t with
      | nil => simp [high] at *;omega
      | cons b s => exact List.mem_cons_of_mem _ (ih (by simp))
    · exact List.mem_cons_self

theorem never {x : Nat} {s : Row} (h : x∉s) : hits s x=0 :=
  List.count_eq_zero_of_not_mem h

theorem account {q : Bool} {m a : Nat} {s : Row} (h : a∈s) (x : Nat) :
    hits (Strip q m a) x ≤ hits (Sheet q m s) x := by
  have p : s.Perm (a::s.erase a) := List.perm_cons_erase h
  have e : (Sheet q m s).Perm (Strip q m a ++ Sheet q m (s.erase a)) :=
    List.Perm.flatMap_right _ p
  unfold hits
  rw [e.count_eq x,List.count_append]
  exact Nat.le_add_right _ _

theorem repeat_law : RepeatLaw := by
  intro m a h
  have lo : 2≤a := h.1
  have scale : a*(m/a)=m := h.2 rfl
  change 2 ≤ hits (Strip false m a) (m/a) ∧ 2 ≤ hits (Strip false m a) (m-m/a)
  let q := m/a
  change a*q=m at scale
  have start : AtIndex false m a 0 = [q,m-q] := by
    change [1*q,m-1*q]=_
    rw [Nat.one_mul]
  have last : AtIndex false m a (a-2) = [m-q,q] := by
    have e : (a-2+1)*q+q=m := by rw [←Nat.succ_mul,show (a-2+1).succ=a by omega,scale]
    change [(a-2+1)*q,m-(a-2+1)*q]=_
    rw [show (a-2+1)*q=m-q by omega,Nat.sub_sub_self (show q≤m from Nat.div_le_self _ _)]
  by_cases small : a=2
  · have e : m-q=q := by rw [small,Nat.two_mul] at scale;omega
    have f : Strip false m a=[q,q] := by
      change (List.range (a-1)).flatMap (AtIndex false m a)=_
      rw [show a-1=1 by omega,show List.range 1=[0] by rfl]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,start,e]
    change 2≤hits _ q ∧ 2≤hits _ (m-q)
    simp [f,hits,e]
  · have f : ∃ t : Row, Strip false m a = [q,m-q] ++ t ++ [m-q,q] := by
      change ∃ t : Row, (List.range (a-1)).flatMap (AtIndex false m a)=_
      rw [show a-1=(a-2)+1 by omega,List.range_succ,List.flatMap_append]
      have init : ∃ t : Row,(List.range (a-2)).flatMap (AtIndex false m a)=[q,m-q]++t := by
        rw [show a-2=(a-3)+1 by omega,List.range_succ_eq_map,List.flatMap_cons,start]
        exact ⟨_,rfl⟩
      obtain ⟨t,ht⟩ := init
      exact ⟨t,by rw [ht,List.flatMap_cons,List.flatMap_nil,List.append_nil,last]⟩
    obtain ⟨t,g⟩ := f
    change 2≤hits _ q ∧ 2≤hits _ (m-q)
    rw [g]
    simp only [hits,List.count_append,List.count_cons,List.count_nil,beq_self_eq_true,ite_true]
    omega

theorem narrower {a b x y : Nat} (h : b ≤ a) (p : 0<b) (f : a*x=b*y) : x≤y := by
  have k := Nat.mul_le_mul_right x h
  rw [f] at k
  exact Nat.le_of_mul_le_mul_left k p

theorem ends_law : EndsLaw := by
  intro m r h hr
  have a := h.2 _ hr
  obtain ⟨l,g⟩ := repeat_law m _ a
  refine ⟨Nat.le_trans l (account hr _),Nat.le_trans g (account hr _),?_⟩
  intro z hz
  obtain ⟨b,hb,mem⟩ := List.mem_flatMap.mp (show z∈r.flatMap (Strip false m) from hz)
  have u := h.2 b hb
  have le : b≤high r := (maximum r _).mp (Nat.le_refl _) _ hb
  have sm : m/high r ≤ m/b :=
    narrower le (Nat.lt_of_lt_of_le (by decide : 0<2) u.1)
      (Eq.trans (a.2 rfl) (Eq.symm (u.2 rfl)))
  have p : m/b≤z := least_law false m b z u mem
  have o := pair_law m b z u mem
  have q : m/b≤m-z := least_law false m b _ u o.2
  have zm : z≤m := o.1
  change m/high r ≤ z ∧ z ≤ m-m/high r
  omega

theorem persist {s t : Row} {z : Nat} (b : Near 1 s t) (p : 2≤hits s z) : z∈t := by
  have q : hits s z ≤ hits t z + 1 := visit_law _ _ _ _ b
  exact List.count_pos_iff.mp (show 0<hits t z by omega)

theorem survives {m n x y : Nat} {u v : Row} (a : Rim m x u) (b : Rim n y v)
    (d : Near 1 u v) : y ≤ x ∧ m-x ≤ n-y :=
  ⟨(b.2.2 _ (persist d a.1)).1,(b.2.2 _ (persist d a.2.1)).2⟩

theorem near_scale_law : NearScaleLaw := by
  intro r t h f d
  change timesAll r = timesAll t
  by_cases hr : 0<r.length
  · have a := ends_law _ _ h (largest hr)
    have ht : 0<t.length := by
      have nonempty := persist d a.1
      cases t
      · exact False.elim (List.not_mem_nil nonempty)
      · simp
    have b := ends_law _ _ f (largest ht)
    have u := survives a b d
    have v := survives b a (reverse_law _ _ _ d)
    have w : timesAll r/high r ≤ timesAll r := Nat.div_le_self _ _
    have z : timesAll t/high t ≤ timesAll t := Nat.div_le_self _ _
    unfold ratio at u v
    omega
  · cases r
    · cases t
      · rfl
      · have b := ends_law _ _ f (largest (by simp))
        exact False.elim (List.not_mem_nil (persist (reverse_law _ _ _ d) b.1))
    · simp at hr

end LostSlip
