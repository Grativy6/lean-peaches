import Window

namespace QuietLine
open RunNames Retired CompleteTable Keep

def Source : Ledger → Seen → Nat → Prop :=
fun l x u => has (post empty zero l) x u

def Slack : Nat → Seen → Nat → Seen → Nat → Nat :=
fun n x u y v => subN (addN v (gap n x y)) u

def Outside : Nat → Seen → Seen → Seen → Nat :=
fun n x y s => addN (gap n (Meet x y) s) (gap n s (Join x y))

def Price : Nat → Seen → Nat → Seen → Nat → Seen → Nat :=
fun n x u y v s => addN (Slack n x u y v) (Outside n x y s)

def PairAt : Nat → Ledger → Seen → Nat → Prop :=
fun n l s k => someSeen (fun x => someN (fun u => someSeen (fun y => someN (fun v =>
  both (Source l x u) (both (Source l y v) (leN (Price n x u y v s) k))))))

def Pinned : Nat → Ledger → Seen → Prop :=
fun n l s => someSeen (fun x => someN (fun u => someSeen (fun y => someN (fun v =>
  both (Source l x u) (both (Source l y v)
    (both (eqN u (addN v (gap n x y))) (eqN (Outside n x y s) zero)))))))

def FaceLaw : Prop :=
allN (fun n => allSeen (fun x => allSeen (fun y => allSeen (fun s =>
  eqN (addN (gap n x s) (gap n s y)) (addN (gap n x y) (Outside n x y s))))))

def WitnessLaw : Prop :=
allN (fun n => allLedger (fun l => implies (Extends n l)
  (allSeen (fun s => someSeen (fun x => someN (fun u => someSeen (fun y => someN (fun v =>
    both (Source l x u) (both (Source l y v)
      (both (eqN u (addN (lower n l s) (gap n x s)))
        (both (eqN (upper n l s) (addN v (gap n s y)))
          (eqN (Width n l s) (Price n x u y v s)))))))))))))

def TwoRowsLaw : Prop :=
allN (fun n => allLedger (fun l => implies (Extends n l)
  (allSeen (fun s => allN (fun k => iffP (leN (Width n l s) k) (PairAt n l s k))))))

def FaceFixLaw : Prop :=
allN (fun n => allLedger (fun l => implies (Extends n l)
  (allSeen (fun s => iffP (eqN (lower n l s) (upper n l s)) (Pinned n l s)))))

def CoverLaw : Prop :=
allN (fun n => allLedger (fun l => implies (Extends n l)
  (allN (fun p => allN (fun q => allN (fun w => iffP (CanPause n l p q w)
    (allSeen (fun s => PairAt n l s (addN (addN p q) w)))))))))

def GuardLaw : Prop :=
allN (fun n => allLedger (fun l => implies (Extends n l)
  (allSeen (fun s => allN (fun r => iffP (AnyAt n l l s r) (PairAt n l s r))))))

def LeftRow : Ledger :=
post (singleton zero) one noRows

def RightRow : Ledger :=
post (singleton one) zero noRows

def TogetherRows : Ledger :=
post (singleton zero) one RightRow

def SharpLaw : Prop :=
both (Extends two TogetherRows)
  (both (eqN (Width two TogetherRows firstTwo) zero)
    (both (eqN (Width two LeftRow firstTwo) one)
      (eqN (Width two RightRow firstTwo) one)))

theorem face_law : FaceLaw := by
  intro n x y s
  unfold eqN addN Outside addN gap
  induction n with
  | zero => rfl
  | succ n ih =>
    cases ex : x n <;> cases ey : y n <;> cases es : s n <;>
      simp [count, Meet, Join, andB, orB, ex, ey, es] at * <;> omega

theorem source_value {n u : Nat} {l : Ledger} {a : Rule} {x : Seen}
    (c : Completion n l a) (h : Source l x u) : a x = u := by
  rcases List.mem_cons.mp h with e|old
  · cases e
    exact ((rule_law n a).mp c.2).1
  · exact c.1 x u old

theorem gap0 (n : Nat) (s : Seen) : gap n empty s = 0 ∧ gap n s empty = count n s := by
  unfold gap
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => simp [count,empty] at *;omega

theorem hitsBottom (n : Nat) (l : Ledger) (s : Seen) :
    ∃ x u, Source l x u ∧ u = lower n l s + gap n x s := by
  induction l with
  | nil => exact ⟨empty,0,List.mem_cons_self,by rw [lower,(gap0 n s).1]⟩
  | cons z l ih =>
    obtain ⟨x,u⟩ := z
    rw [lower]
    by_cases big : lower n l s < u-gap n x s
    · exact ⟨x,u,List.mem_cons_of_mem _ List.mem_cons_self,by omega⟩
    · obtain ⟨y,v,m,e⟩ := ih
      refine ⟨y,v,?_,by omega⟩
      rcases List.mem_cons.mp m with h|row
      · exact List.mem_cons.mpr (Or.inl h)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ row)

theorem hitsTop (n : Nat) (l : Ledger) (s : Seen) :
    ∃ y v, Source l y v ∧ upper n l s = v + gap n s y := by
  induction l with
  | nil => exact ⟨empty,0,List.mem_cons_self,by rw [upper,(gap0 n s).2];omega⟩
  | cons z l ih =>
    obtain ⟨x,u⟩ := z
    rw [upper]
    by_cases small : u+gap n s x < upper n l s
    · exact ⟨x,u,List.mem_cons_of_mem _ List.mem_cons_self,by omega⟩
    · obtain ⟨y,v,m,e⟩ := ih
      refine ⟨y,v,?_,by omega⟩
      rcases List.mem_cons.mp m with h|row
      · exact List.mem_cons.mpr (Or.inl h)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ row)

theorem anchors {n u v : Nat} {l : Ledger} {x y : Seen}
    (ok : Extends n l) (r : Source l x u) (t : Source l y v) (s : Seen) :
    u ≤ v + gap n x y ∧ u ≤ lower n l s + gap n x s ∧ upper n l s ≤ v + gap n s y := by
  obtain ⟨a,b⟩ := whole ok
  have lo := ((rule_law n _).mp a.2).2
  have hi := ((rule_law n _).mp b.2).2
  have h : lower n l x ≤ lower n l y + gap n x y := lo x y
  have j : lower n l x ≤ lower n l s + gap n x s := lo x s
  have k : upper n l s ≤ upper n l y + gap n s y := hi s y
  rw [source_value a r,source_value a t] at h
  rw [source_value a r] at j
  rw [source_value b t] at k
  exact ⟨h,j,k⟩

theorem witness_law : WitnessLaw := by
  intro n l ok s
  obtain ⟨x,u,r,i⟩ := hitsBottom n l s
  obtain ⟨y,v,t,j⟩ := hitsTop n l s
  refine ⟨x,u,y,v,r,t,i,j,?_⟩
  have a := (anchors ok r t s).1
  have h : gap n x s + gap n s y = gap n x y + Outside n x y s := face_law n x y s
  unfold eqN Width Price Slack subN addN
  omega

theorem two_rows_law : TwoRowsLaw := by
  intro n l ok s k
  constructor
  · intro lim
    obtain ⟨x,u,y,v,r,t,_,_,e⟩ := witness_law n l ok s
    exact ⟨x,u,y,v,r,t,Nat.le_trans (Nat.le_of_eq (Eq.symm e)) lim⟩
  · rintro ⟨x,u,y,v,r,t,e⟩
    obtain ⟨a,b,c⟩ := anchors ok r t s
    have h : gap n x s + gap n s y = gap n x y + Outside n x y s := face_law n x y s
    unfold leN Price Slack subN addN at e
    unfold leN Width subN
    omega

theorem face_fix_law : FaceFixLaw := by
  intro n l ok s
  constructor
  · intro fixed
    obtain ⟨x,u,y,v,r,t,_,_,e⟩ := witness_law n l ok s
    have a := (anchors ok r t s).1
    unfold eqN Price Width Slack subN addN at e
    unfold eqN at fixed
    refine ⟨x,u,y,v,r,t,?_,?_⟩ <;> simp only [eqN, addN, zero] <;> omega
  · rintro ⟨x,u,y,v,r,t,e,d⟩
    obtain ⟨_,b,c⟩ := anchors ok r t s
    have h : gap n x s + gap n s y = gap n x y + Outside n x y s := face_law n x y s
    have lim := (squeeze (whole ok).1 s).2
    unfold eqN addN at e
    unfold eqN zero at d
    unfold eqN
    omega

theorem cover_law : CoverLaw := by
  intro n l ok p q w
  refine (trade_law n l ok p q w).trans ?_
  exact ⟨fun h s => (two_rows_law n l ok s _).mp (h s),
         fun h s => (two_rows_law n l ok s _).mpr (h s)⟩

theorem guard_law : GuardLaw :=
  fun n l ok s r => (width_law n l ok s r).trans (two_rows_law n l ok s r)

theorem sharp_law : SharpLaw := by
  refine ⟨(CompleteTable.exact_law _ _).mpr ?_,rfl,rfl,rfl⟩
  intro x u hx
  simp only [TogetherRows,RightRow,post,has,noRows,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with e|e <;> cases e <;> refine ⟨by unfold leN;decide,?_⟩ <;>
    intro y v hy <;>
    simp only [TogetherRows,RightRow,post,has,noRows,List.mem_cons,List.not_mem_nil,or_false] at hy <;>
    rcases hy with h|h <;> cases h <;> unfold leN addN <;> decide


def mini : Seen → Nat → Seen → Nat → Ledger :=
fun x u y v => post x u (post y v noRows)

def ReceiptLaw : Prop :=
allN (fun n => allLedger (fun l => implies (Extends n l)
  (allSeen (fun s => someSeen (fun x => someN (fun u => someSeen (fun y => someN (fun v =>
     both (Source l x u) (both (Source l y v)
       (both (Extends n (mini x u y v))
         (both (eqN (lower n (mini x u y v) s) (lower n l s))
               (eqN (upper n (mini x u y v) s) (upper n l s)))))))))))))

theorem receipt_law : ReceiptLaw := by
  intro n l ok s
  obtain ⟨x,u,y,v,r,t,ex,ey,_⟩ := witness_law n l ok s
  have carry (a : Rule) (h : Completion n l a) : Completion n (mini x u y v) a := by
    refine ⟨?_,h.2⟩
    intro i g m
    simp only [has,mini,post,noRows,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with z|z
    · cases z;exact source_value h r
    · cases z;exact source_value h t
  have small := carry _ (whole ok).1
  have large := carry _ (whole ok).2
  have good : Extends n (mini x u y v) := ⟨_,small⟩
  have rx : Source (mini x u y v) x u := List.mem_cons_of_mem _ List.mem_cons_self
  have ty : Source (mini x u y v) y v :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨_,b,c⟩ := anchors good rx ty s
  have lo := (squeeze small s).1
  have hi := (squeeze large s).2
  unfold eqN addN at ex ey
  exact ⟨x,u,y,v,r,t,good,show lower n (mini x u y v) s = lower n l s by omega,
     show upper n (mini x u y v) s = upper n l s by omega⟩

end QuietLine
