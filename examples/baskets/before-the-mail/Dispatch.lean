import Matches

namespace BeforeMail
open RunNames LineItems BlindTables SecondPeak LostSlip

def Replace : Nat → Row → Row → Prop :=
fun a r t => someRow (fun s =>
  both (sameBag r (push three s)) (sameBag t (push a s)))

def Between : Row → Row → Prop :=
fun v w => someRow (fun p => both (Near one v p) (Near two w p))

def Street : Row → Row → Row → Row → Prop :=
fun r s i1 i2 => both (sameBag r i1) (either (StepTo s i2) (StepTo i2 s))

def PairRoute : Row → Row → Row → Row → Prop :=
fun u v w t => both (Trip three u v w t) (deny (ExactMail u v w t))

def ReplacementLaw : Prop :=
allN (fun a => allRows (fun r => allRows (fun t => implies (neN a three) (iffP (Turn a three r t) (Replace a r t)))))

def UnequalLaw : Prop :=
allRows (fun r => allRows (fun t => implies (StepTo r t) (deny (sameBag r t))))

def AppendLaw : Prop :=
allN (fun k => allRows (fun v => allRows (fun w => allRows (fun u => implies (Near k v w) (Near k (unite v u) (unite w u))))))

def TouchLaw : Prop :=
allN (fun m => allRows (fun r => allRows (fun t => implies (StepTo r t) (Between (Second m r) (Second m t)))))

def RoadLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun i1 => allRows (fun i2 => allRows (fun u => allRows (fun v => allRows (fun w => allRows (fun t => implies (Explains r s u v) (implies (Explains i1 i2 w t)
  (implies (Trip three u v w t) (both (sameBag r i1) (Shape s i2))))))))))))

def EdgeLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun i1 => allRows (fun i2 => allRows (fun u => allRows (fun v => allRows (fun w => allRows (fun t => implies (Explains r s u v) (implies (Explains i1 i2 w t)
  (iffP (PairRoute u v w t) (Street r s i1 i2)))))))))))

theorem replacement_law : ReplacementLaw := by
  intro a r t ne
  change a≠3 at ne
  constructor
  · intro e
    change (a::r).Perm (3::t) at e
    have h : 3∈r := (List.mem_cons.mp (e.mem_iff.mpr List.mem_cons_self)).resolve_left (Ne.symm ne)
    have p := List.perm_cons_erase h
    exact ⟨_,p,(e.symm.trans ((p.cons a).trans (List.Perm.swap 3 a _))).cons_inv⟩
  · rintro ⟨s,p,q⟩
    change r.Perm (3::s) at p
    change t.Perm (a::s) at q
    exact (p.cons a).trans ((List.Perm.swap 3 a _).trans (q.symm.cons 3))

theorem one_three {r t : Row} (h : StepTo r t) :
    hits r 3=hits t 3+1 := by
  rcases h with h|h
  · obtain ⟨s,p,q⟩ := (replacement_law 2 r t (show 2≠3 by decide)).mp h
    change r.Perm (3::s) at p
    change t.Perm (2::s) at q
    unfold hits
    rw [p.count_eq 3,q.count_eq 3]
    simp
  · obtain ⟨s,p,q⟩ := (replacement_law 4 r t (show 4≠3 by decide)).mp h
    change r.Perm (3::s) at p
    change t.Perm (4::s) at q
    unfold hits
    rw [p.count_eq 3,q.count_eq 3]
    simp

theorem unequal_law : UnequalLaw := by
  intro r t h p
  have x := one_three h
  have y : hits r 3=hits t 3 := List.Perm.count_eq p 3
  omega

theorem append_law : AppendLaw := by
  rintro k v w u ⟨p,q,x,y,h⟩
  refine ⟨p,q,x,y,List.perm_iff_count.mpr ?_⟩
  intro n
  have e := offset h n
  unfold hits at e
  simp only [unite,List.count_append]
  omega

theorem prefix_near {k : Nat} {u v : Row} (h : Near k u v) (x : Nat) :
    Near k (x::u) (x::v) :=
  reorder_law _ _ _ _ _ (append_law _ _ _ [x] h) List.perm_append_comm List.perm_append_comm

theorem short_near {k : Nat} (u v : Row) (l : u.length≤k) (r : v.length≤k) :
    Near k u v := ⟨v,u,r,l,List.perm_append_comm⟩

theorem part_between (m a : Nat) (c : a=2 ∨ a=4) :
    Between (Strip true m 3) (Strip true m a) := by
  rcases c with rfl|rfl
  · refine ⟨[m*3,m*4,m*2],prefix_near (prefix_near (short_near [m*3] [m*2]
      (Nat.le_refl _) (Nat.le_refl _)) _) _,?_⟩
    have t := append_law 2 [m*2] [m*3,m*4] [m*2]
      (short_near _ _ (show 1≤2 by decide) (Nat.le_refl _))
    exact t
  · refine ⟨[m*3,m*4,m*6],prefix_near (prefix_near (short_near [m*3] [m*6]
      (Nat.le_refl _) (Nat.le_refl _)) _) _,?_⟩
    have p := prefix_near (prefix_near
      (short_near [m*6,m*4] [m*3] (k:=2) (Nat.le_refl _) (show 1≤2 by decide)) (m*6)) (m*4)
    exact reorder_law _ _ _ _ _ p (List.Perm.refl _)
      (((List.Perm.swap (m*3) (m*6) []).cons (m*4)).trans (List.Perm.swap (m*3) (m*4) _))

theorem moved {m a : Nat} {r t : Row} (h : Turn a 3 r t) (c : a=2 ∨ a=4) :
    Between (Second m r) (Second m t) := by
  obtain ⟨w,l,g⟩ := (replacement_law a r t (show a≠3 by omega)).mp h
  obtain ⟨u,x,y⟩ := part_between m a c
  have e : (Second m r).Perm (Strip true m 3++Second m w) := List.Perm.flatMap_right _ l
  have f : (Second m t).Perm (Strip true m a++Second m w) := List.Perm.flatMap_right _ g
  exact ⟨u++Second m w,reorder_law _ _ _ _ _ (append_law _ _ _ _ x) e.symm (List.Perm.refl _),
    reorder_law _ _ _ _ _ (append_law _ _ _ _ y) f.symm (List.Perm.refl _)⟩

theorem touch_law : TouchLaw := by
  intro m r t h
  rcases h with h|h
  · exact moved (a:=2) h (Or.inl rfl)
  · exact moved (a:=4) h (Or.inr rfl)

theorem road_law : RoadLaw := by
  rintro r s i j u v w t h d ⟨a,b,e,f,g⟩
  have ok : Locked r s i j a b :=
    ⟨h.1,d.1,e,reorder_law _ _ _ _ _ f h.2.1 d.2.1,reorder_law _ _ _ _ _ g h.2.2 d.2.2⟩
  have p := (unchanged_law _ _ _ _ _ _ ok).1
  have k := (width_law _ _ h.1).2
  have l := (width_law _ _ d.1).2
  have z : Near b (Second (timesAll r) s) (Second (timesAll i) j) := ok.2.2.2.2
  have eq : timesAll r=timesAll i := scale_fixed_law _ _ _ _ _ _ ok
  rw [←eq] at l z
  change a+b≤3 at e
  exact ⟨p,reduce_law (timesAll r) s j ⟨k,l,(odd_keep h.1).trans (odd_keep d.1).symm,
    higher_law _ _ _ _ (show b≤3 by omega) z⟩⟩

theorem corridor {r s i j u v w t : Row} (h : Explains r s u v) (d : Explains i j w t)
    (p : sameBag r i) (x : StepTo s j) :
    ∃ a b, Trip 1 u v a b ∧ Trip 2 w t a b := by
  have eq := product_eq (r:=r) (t:=i) p
  have f : u.Perm w := (List.Perm.trans h.2.1
    (show List.Perm (Sheet off (timesAll r) r) (Sheet off (timesAll i) i) by
      rw [eq];exact List.Perm.flatMap_right _ p)).trans (List.Perm.symm d.2.1)
  obtain ⟨b,l,g⟩ := touch_law (timesAll r) s j x
  rw [eq] at g
  exact ⟨u,b,⟨0,1,Nat.le_refl _,same_law _ _ _ (List.Perm.refl _),
    reorder_law _ _ _ _ _ l (List.Perm.symm h.2.2) (List.Perm.refl _)⟩,
    ⟨0,2,Nat.le_refl _,same_law _ _ _ f.symm,
    reorder_law _ _ _ _ _ g (List.Perm.symm d.2.2) (List.Perm.refl _)⟩⟩

theorem escape {r s i j u v w t : Row} (h : Explains r s u v) (d : Explains i j w t)
    (p : sameBag r i) (x : StepTo s j) : PairRoute u v w t := by
  obtain ⟨a,b,l,g⟩ := corridor h d p x
  refine ⟨round_law _ _ _ _ _ _ _ _ l (back_law _ _ _ _ _ g),?_⟩
  rintro ⟨f,k⟩
  have other : Explains i j u v := ⟨d.1,List.Perm.trans f d.2.1,List.Perm.trans k d.2.2⟩
  exact unequal_law s j x (only_law _ _ _ _ _ _ h other).2

theorem edge_law : EdgeLaw := by
  intro r s i j u v w t h d
  constructor
  · rintro ⟨g,e⟩
    obtain ⟨p,k⟩ := road_law _ _ _ _ _ _ _ _ h d g
    refine ⟨p,?_⟩
    rcases k with x|x|x
    · have y := transport_law _ _ _ _ _ _ h p x
      exact False.elim (e ⟨List.Perm.trans y.2.1 (List.Perm.symm d.2.1),
        List.Perm.trans y.2.2 (List.Perm.symm d.2.2)⟩)
    · exact Or.inl x
    · exact Or.inr x
  · rintro ⟨p,x|x⟩
    · exact escape h d p x
    · obtain ⟨l,e⟩ := escape d h (List.Perm.symm p) x
      exact ⟨back_law _ _ _ _ _ l,fun y => e ⟨List.Perm.symm y.1,List.Perm.symm y.2⟩⟩

end BeforeMail
