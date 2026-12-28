import Levels

namespace BeforeMail
open RunNames LineItems BlindTables SecondPeak LostSlip

def Trapped : Nat → Row → Row → Nat → Nat → Nat → Prop :=
fun m r t c d p => both (Close m r (times m two) t)
 (both (leN two c) (both (leN two d) (both (leN p one)
   (both (eqN (high r) (addN c c)) (eqN (high t) (Span d p))))))

def DecomposeLaw : Prop :=
allN (fun m => allRows (fun r => allRows (fun t => implies (Close m r (times m two) t)
  (someN (fun c => someN (fun d => someN (fun p => Trapped m r t c d p)))))))

def GapLaw : Prop :=
allN (fun m => allRows (fun r => allRows (fun t => allN (fun c => allN (fun d => allN (fun k => implies (Trapped m r t c d k)
  (both (eqN k zero) (either (eqN (Crown m c one) (Crown (times m two) d zero))
   (eqN (addN (Crown m c one) (times m two)) (Crown (times m two) d zero)))) ))))))

def PreventLaw : Prop :=
allN (fun m => allRows (fun r => allRows (fun t => deny (Close m r (times m two) t))))

def OneScaleLaw : Prop :=
allN (fun m => allRows (fun r => allN (fun n => allRows (fun t => implies (Close m r n t) (eqN m n)))))

theorem decompose_law : DecomposeLaw := by
  intro m r t h
  have ar := top_mem h.1
  obtain ⟨c,e⟩ := (carry_law _ _ _ _ h ar).1
  change high r=c+c at e
  have lo : 4≤high r := minimum_law _ _ _ _ h ar
  have hc : 2≤c := by omega
  have ht : 2≤high t := (h.2.1.1.2 _ (top_mem h.2.1)).1
  have u : 3≤high t := by
    by_cases ok : 3≤high t
    · exact ok
    have flat : high (Second (m*2) t)=m*2*2 :=
      (flat_law (m*2) t _ (attends h.2.1) (show high t=2 by omega)).1
    have present := (window_law _ _ _ c h e hc).2 0 (show 0<c by omega)
    have b := upper_mem (show Tier m c 0∈Second (m*2) t from present)
    have lt := Nat.mul_lt_mul_of_pos_left
      (show 2*2<c*(c+1) from Nat.lt_of_lt_of_le (by decide : 2*2<2*3)
       (Nat.mul_le_mul hc (Nat.succ_le_succ hc))) (show 0<m from h.1.1.1)
    change m*(c*(c+1)) ≤ _ at b
    rw [flat,Nat.mul_assoc] at b
    exact False.elim (Nat.not_le_of_lt lt b)
  let d := (high t+1)/2
  let p := high t+1-2*d
  refine ⟨c,d,p,h,hc,show 2≤d by unfold d;omega,
    show p≤1 by unfold p d;omega,e,?_⟩
  unfold eqN Span addN minus one p d
  omega

theorem second_upper {x : Nat} {v : Row} (mem : x∈v) (lt : x<high v) :
    x ≤ below v (high v) :=
  upper_mem (List.mem_filter.mpr ⟨mem,decide_eq_true lt⟩)

theorem gap_law : GapLaw := by
  rintro m r t c d p ⟨h,hc,hd,hp,e,s⟩
  have hm : 0<m := h.1.1.1
  obtain ⟨aa,carry⟩ := window_law _ _ _ c h e hc
  obtain ⟨⟨bb,dd⟩,top,next⟩ := peak_law _ _ _ d p (attends h.2.1) hd hp s
  let U := Second m r
  let V := Second (m*2) t
  let H := Crown m c 1
  let K := Crown (m*2) d p
  let J := Shelf (m*2) d p
  change high U=H at aa
  change high V=K at bb
  change below V (high V)=J at dd
  change hits V K=(p+1)*hits t (Span d p) at top
  change 2*hits t (Span d p)≤hits V J at next
  have occ : 0<hits t (Span d p) :=
    List.count_pos_iff.mpr (Eq.mp (congrArg (fun x => x∈t) (show high t=Span d p from s)) (top_mem h.2.1))
  have j : J≤H := by
    rw [←aa]
    exact upper_mem (persist (s:=V) (reverse_law _ _ _ h.2.2) (show 2≤hits V J by omega))
  change 2≤c at hc
  have first : H∈V := carry 0 (show 0<c by omega)
  have second : Tier m c 1∈V := carry 1 hc
  have delta : Tier m c 1 + (m*2)=H := (tier_law m c 1 hc).2
  have hk : H≤K := Nat.le_trans (upper_mem first) (Nat.le_of_eq bb)
  have z : p=0 := by
    by_cases o : p=0
    · exact o
    change p≤1 at hp
    have pe : p=1 := by omega
    have kn : 2≤hits V K := by rw [top,show p+1=2 by omega];omega
    have ku : K≤H := by
      rw [←aa]
      exact upper_mem (persist (s:=V) (reverse_law _ _ _ h.2.2) kn)
    have y := second_upper second (show Tier m c 1<high V by omega)
    rw [dd] at y
    have diff : J=K-(m*2)*2 := by
      have tmp : J=K-(m*2)*(p+1) := rfl
      rw [pe] at tmp
      exact tmp
    have enough : 2*2 ≤ d*(d+p) := Nat.mul_le_mul hd (Nat.le_trans hd (Nat.le_add_right _ _))
    have wide : m*2*4≤K := Nat.mul_le_mul_left (m*2) enough
    omega
  have diff : J=K-m*2 := by
    have tmp : J=K-(m*2)*(p+1) := rfl
    rwa [z,Nat.zero_add,Nat.mul_one] at tmp
  have decide : H=K ∨ H+m*2=K := by
    rcases Nat.eq_or_lt_of_le hk with a|a
    · exact Or.inl a
    have u := second_upper first (show H<high V by omega)
    rw [dd] at u
    exact Or.inr (by omega)
  refine ⟨z,?_⟩
  change H=Crown (m*2) d 0 ∨ H+m*2=Crown (m*2) d 0
  rw [←z]
  exact decide

theorem six_or_more (c d : Nat) (hc : 2≤c) (hd : 2≤d) (h : c*(c+1)=2*(d*d)) :
    3≤c ∧ 4≤d := by
  have q := Nat.mul_le_mul hd hd
  have a : 3≤c := by
    rcases Nat.eq_or_lt_of_le hc with eq|gt
    · rw [←eq] at h
      omega
    · exact gt
  have f := Nat.mul_le_mul a (show 4≤c+1 by omega)
  rcases (show d=2 ∨ d=3 ∨ 4≤d by omega) with e|e|e
  · rw [e] at h;omega
  · rw [e] at h
    have u : 4≤c := by
      rcases Nat.eq_or_lt_of_le a with eq|gt
      · rw [←eq] at h;omega
      · exact gt
    have z := Nat.mul_le_mul u (show 5≤c+1 by omega)
    omega
  · exact ⟨a,e⟩

theorem prevent_law : PreventLaw := by
  intro m r t h
  obtain ⟨c,d,p,ok⟩ := decompose_law _ _ _ h
  obtain ⟨z,g⟩ := gap_law _ _ _ _ _ _ ok
  obtain ⟨_,hc,hd,_,e,s⟩ := ok
  change p=0 at z
  subst p
  have hm : 0<m := h.1.1.1
  have carry := (window_law _ _ _ c h e hc).2
  change 2≤c at hc
  change 2≤d at hd
  rcases g with same|shift
  · change m*(c*(c+1))=m*2*(d*d) at same
    rw [Nat.mul_assoc] at same
    obtain ⟨a,b⟩ := six_or_more _ _ hc hd (Nat.eq_of_mul_eq_mul_left hm same)
    apply hidden_law m d 3 _ t hm s (show 2≤3 by decide) (Nat.le_refl _) b (carry 2 a)
    have q : Tier m c 2 + m*6=Crown m c 1 := (tier_law m c 2 a).2
    change Tier m c 2 + m*2*3=m*2*(d*d)
    rw [Nat.mul_assoc m 2 3,Nat.mul_assoc m 2 (d*d)]
    exact Eq.trans q same
  · have hi : 2<d := by
      rcases Nat.eq_or_lt_of_le hd with eq|gt
      · subst d
        change m*(c*(c+1))+m*2=m*2*4 at shift
        rw [←Nat.mul_add,Nat.mul_assoc] at shift
        have a := Nat.eq_of_mul_eq_mul_left hm shift
        have y : c=2 := by
          rcases Nat.eq_or_lt_of_le hc with x|x
          · exact x.symm
          · have f := Nat.mul_le_mul x (show 4≤c+1 by omega)
            omega
        subst c
        exact False.elim (four_law _ _ _ h e (Nat.le_of_eq s))
      · exact gt
    apply hidden_law m d 2 _ t hm s (Nat.le_refl _) (show 2≤3 by decide) hi (carry 1 hc)
    have q : Tier m c 1 + m*2=Crown m c 1 := (tier_law m c 1 hc).2
    change Crown m c 1 +m*2=Crown (m*2) d 0 at shift
    change Tier m c 1 +m*2*2=Crown (m*2) d 0
    omega

theorem one_scale_law : OneScaleLaw := by
  intro m r n t h
  rcases Nat.lt_trichotomy m n with x|x|x
  · have e := BeforeMail.ratio_law _ _ _ _ h x
    change n=m*2 at e
    subst n
    exact False.elim (prevent_law _ _ _ h)
  · exact x
  · have g : Close n t m r := ⟨h.2.1,h.1,reverse_law _ _ _ h.2.2⟩
    have e := BeforeMail.ratio_law _ _ _ _ g x
    change m=n*2 at e
    subst m
    exact False.elim (prevent_law _ _ _ g)

end BeforeMail
