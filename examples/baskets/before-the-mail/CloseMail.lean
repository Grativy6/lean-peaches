import OneScale

namespace BeforeMail
open RunNames LineItems BlindTables SecondPeak LostSlip

def Paired : Row → Prop :=
fun u => allN (fun x => Doubled (hits u x))

def ThreeLaw : Prop :=
allRows (fun r => implies (eqN (total r) three)
  (someN (fun x => deny (Doubled (hits r x)))))

def DiscardLaw : Prop :=
allRows (fun u => allRows (fun v => implies (Paired u) (implies (Paired v)
  (implies (Near three u v) (Near two u v)))))

def Locked : Row → Row → Row → Row → Nat → Nat → Prop :=
fun r s i1 i2 a b => both (Valid r s) (both (Valid i1 i2)
  (both (leN (addN a b) three)
    (both (Near a (Side off r s) (Side off i1 i2))
          (Near b (Side lit r s) (Side lit i1 i2)))))

def ScaleFixedLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun i1 => allRows (fun i2 => allN (fun a => allN (fun b => implies (Locked r s i1 i2 a b) (eqN (timesAll r) (timesAll i1))))))))

def UnchangedLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun i1 => allRows (fun i2 => allN (fun a => allN (fun b => implies (Locked r s i1 i2 a b) (both (sameBag r i1)
  (sameBag (Side off r s) (Side off i1 i2)))))))))

theorem three_law : ThreeLaw := by
  intro r h
  change r.length=3 at h
  match r with
  | [x,y,z] =>
    by_cases a : x=y
    · subst y
      refine ⟨z,?_⟩
      rintro ⟨k,g⟩
      change [x,x,z].count z=k+k at g
      simp only [List.count_cons,List.count_nil,beq_self_eq_true,ite_true] at g
      omega
    · by_cases b : x=z
      · subst z
        refine ⟨y,?_⟩
        rintro ⟨k,g⟩
        change [x,y,x].count y=k+k at g
        simp [a] at g
        omega
      · refine ⟨x,?_⟩
        rintro ⟨k,g⟩
        change [x,y,z].count x=k+k at g
        simp [Ne.symm a,Ne.symm b] at g
        omega
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at h

theorem trim {u v p q : Row} (a : Paired u) (b : Paired v)
    (l : p.length=3) (r : q.length≤3) (h : (u++p).Perm (v++q)) : Near 2 u v := by
  obtain ⟨x,odd⟩ := three_law p l
  have mem : x∈p := by
    by_cases j : x∈p
    · exact j
    · exact False.elim (odd ⟨0,never j⟩)
  have alsoMem : x∈q := by
    obtain ⟨i,e⟩ := a x
    obtain ⟨j,f⟩ := b x
    change hits u x=i+i at e
    change hits v x=j+j at f
    have eq := offset (p:=u) (q:=v) (r:=p) (s:=q) h x
    by_cases s : x∈q
    · exact s
    have k := never s
    exact False.elim (odd ⟨j-i,show hits p x=(j-i)+(j-i) by omega⟩)
  have g := List.perm_cons_erase mem
  have k := List.perm_cons_erase alsoMem
  have c := g.length_eq
  have d := k.length_eq
  simp only [List.length_cons] at c d
  refine ⟨p.erase x,q.erase x,show (p.erase x).length≤2 by omega,
    show (q.erase x).length≤2 by omega,List.perm_iff_count.mpr ?_⟩
  intro y
  have e := h.count_eq y
  rw [List.count_append,List.count_append,g.count_eq y,k.count_eq y,List.count_cons,List.count_cons] at e
  simp only [unite,List.count_append]
  omega

theorem discard_law : DiscardLaw := by
  rintro u v a b ⟨p,q,l,r,h⟩
  change p.length≤3 at l
  change q.length≤3 at r
  change (u++p).Perm (v++q) at h
  rcases Nat.lt_or_eq_of_le l with c|c
  · rcases Nat.lt_or_eq_of_le r with d|d
    · exact ⟨p,q,show p.length≤2 by omega,show q.length≤2 by omega,h⟩
    · exact reverse_law _ _ _ (trim b a d l h.symm)
  · exact trim a b c r h

theorem scale_fixed_law : ScaleFixedLaw := by
  rintro r s i j a b ⟨h,d,e,f,g⟩
  change a+b≤3 at e
  obtain ⟨hr,hs⟩ := width_law _ _ h
  obtain ⟨hi,hj⟩ := width_law _ _ d
  rcases (show a≤1 ∨ b≤1 by omega) with p|p
  · exact near_scale_law r i hr hi (higher_law _ _ _ _ p f)
  · exact one_scale_law _ s _ j
      ⟨⟨hs,h.2.2.1⟩,⟨hj,d.2.2.1⟩,higher_law _ _ _ _ p g⟩

theorem unchanged_law : UnchangedLaw := by
  intro r s i j a b ok
  have same := scale_fixed_law _ _ _ _ _ _ ok
  change timesAll r=timesAll i at same
  obtain ⟨h,d,e,f,_⟩ := ok
  change a+b≤3 at e
  have hr := (width_law _ _ h).1
  have hi := (width_law _ _ d).1
  change Near a (Sheet off (timesAll r) r) (Sheet off (timesAll i) i) at f
  rw [←same] at hi f
  have l : Paired (Sheet off (timesAll r) r) := fun x => pair_price_law _ _ x hr
  have k : Paired (Sheet off (timesAll r) i) := fun x => pair_price_law _ _ x hi
  have p : r.Perm i := first_law _ _ _ hr hi same
    (discard_law _ _ l k (higher_law _ _ _ _ (show a≤3 by omega) f))
  refine ⟨p,?_⟩
  change (Sheet off (timesAll r) r).Perm (Sheet off (timesAll i) i)
  rw [same]
  exact List.Perm.flatMap_right _ p

end BeforeMail
