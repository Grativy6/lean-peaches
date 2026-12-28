import OddGap

namespace LostSlip
open RunNames LineItems BlindTables SecondPeak

def Anchor : Nat → Nat → Prop :=
fun a b => both (leN a two) (both (leN b two)
  (either (leN a one) (eqN b zero)))

def ExactMail : Row → Row → Row → Row → Prop :=
fun u v w t => both (sameBag u w) (sameBag v t)

def Rival : Nat → Nat → Prop :=
fun a b => someRow (fun u => someRow (fun v => someRow (fun w => someRow (fun t => someRow (fun p => someRow (fun q => both (Possible u v) (both (Possible w t)
  (both (deny (ExactMail u v w t))
    (both (Trip a u v p q) (Trip b w t p q))))))))))

def Loss : Nat → Row → Row → Row → Row → Prop :=
fun k u v w t => someRow (fun p => someRow (fun q =>
  both (leN (addN (total p) (total q)) k)
    (both (sameBag u (unite w p)) (sameBag v (unite t q)))))

def SixTwos : Row :=
push two (push two (push two (push two (push two (push two (blank))))))

def AfterOne : Row :=
push two (push two (push two (push two (push two (push three (blank))))))

def AfterTwo : Row :=
push two (push two (push two (push two (push three (push three (blank))))))

def NewPeak : Row :=
push two (push two (push two (push two (push three (push four (push three (blank)))))))

def Stem : Row :=
push two (push two (push two (push two (blank))))

def ReorderLaw : Prop :=
allN (fun k => allRows (fun u => allRows (fun v => allRows (fun w => allRows (fun t => implies (Near k u v)
  (implies (sameBag u w) (implies (sameBag v t) (Near k w t))))))))

def AnchorLaw : Prop :=
allN (fun a => allN (fun b => allRows (fun r => allRows (fun s => allRows (fun i1 => allRows (fun i2 => allRows (fun u => allRows (fun v => allRows (fun w => allRows (fun t => implies (Anchor a b)
  (implies (Explains r s u v) (implies (Explains i1 i2 w t)
    (implies (Near a u w) (implies (Near b v t)
     (both (sameBag r i1) (sameBag s i2))))))))))))))))

def DistanceLaw : Prop :=
allRows (fun u => allRows (fun v => allRows (fun w => allRows (fun t => implies (Possible u v) (implies (Possible w t)
  (implies (Trip two u v w t) (ExactMail u v w t)))))))

def TripLaw : Prop :=
allN (fun k => allN (fun d => allRows (fun u => allRows (fun v => allRows (fun w => allRows (fun t => implies (leN k d) (implies (Trip k u v w t) (Trip d u v w t))))))))

def UniqueLaw : Prop :=
allRows (fun r => allRows (fun s => allRows (fun i1 => allRows (fun i2 => allRows (fun u => allRows (fun v => allRows (fun w => allRows (fun t => allRows (fun p => allRows (fun q => implies (Explains r s u v) (implies (Explains i1 i2 w t)
  (implies (Trip one u v p q) (implies (Trip one w t p q)
    (both (sameBag r i1) (sameBag s i2)))))))))))))))

def WitnessLaw : Prop :=
both (Possible blank SixTwos) (both (Possible blank NewPeak)
  (both (deny (ExactMail blank SixTwos blank NewPeak))
    (both (Trip one blank SixTwos blank AfterOne)
      (both (Trip one blank AfterOne blank AfterTwo)
        (Trip one blank AfterTwo blank NewPeak)))))

def SharpLaw : Prop :=
allN (fun a => allN (fun b => iffP (Rival a b) (leN three (addN a b))))

def EraseLaw : Prop :=
allN (fun k => allRows (fun u => allRows (fun v => allRows (fun w => allRows (fun t => implies (Loss k u v w t) (Trip k u v w t))))))

theorem reorder_law : ReorderLaw := by
  rintro k u v w t ⟨p,q,l,r,h⟩ s e
  change u.Perm w at s
  change v.Perm t at e
  exact ⟨p,q,l,r,(s.symm.append_right p).trans (List.Perm.trans h (e.append_right q))⟩

theorem odd_keep {r s : Row} (h : Valid r s) : Keep true s=1 := by
  have x : decide (s.length%2=1)=true := h.2.2.2
  have p := of_decide_eq_true x
  change s.length-2*(s.length/2)=1
  omega

theorem anchor_law : AnchorLaw := by
  rintro a b r s i j u v w t ⟨l,g,alt⟩ ⟨h,f,k⟩ ⟨d,z,y⟩ p q
  obtain ⟨hr,hs⟩ := width_law _ _ h
  obtain ⟨hi,hj⟩ := width_law _ _ d
  have left := reorder_law _ _ _ _ _ p f z
  have right := reorder_law _ _ _ _ _ q k y
  have e : timesAll r=timesAll i := by
    rcases alt with x|x
    · exact near_scale_law _ _ hr hi (higher_law _ _ _ _ x left)
    · change b=0 at x
      subst b
      have c : v.Perm t := (equal_law _ _).mp q
      have m := (necessity_law r s v ⟨h,k⟩).1
      have n := (necessity_law i j v ⟨d,c.trans y⟩).1
      exact Eq.trans m (Eq.symm n)
  rw [←e] at hi hj left right
  exact ⟨first_law _ _ _ hr hi e (higher_law _ _ _ _ l left),
    second_bag_law _ _ _ hs hj ((odd_keep h).trans (odd_keep d).symm)
      (higher_law _ _ _ _ g right)⟩

theorem affordable {a b : Nat} (e : a+b≤2) : Anchor a b := by
  change a≤2 ∧ b≤2 ∧ (a≤1 ∨ b=0)
  omega

theorem distance_law : DistanceLaw := by
  rintro u v w t ⟨r,s,h⟩ ⟨i,j,d⟩ ⟨a,b,e,p,q⟩
  obtain ⟨x,y⟩ := anchor_law _ _ _ _ _ _ _ _ _ _ (affordable e) h d p q
  have g := transport_law _ _ _ _ _ _ h x y
  exact ⟨List.Perm.trans g.2.1 (List.Perm.symm d.2.1),
         List.Perm.trans g.2.2 (List.Perm.symm d.2.2)⟩

theorem trip_law : TripLaw := by
  rintro k d u v w t h ⟨a,b,e,x,y⟩
  exact ⟨a,b,Nat.le_trans e h,x,y⟩

theorem unique_law : UniqueLaw := by
  intro r s i j u v w t p q h d l g
  obtain ⟨a,b,e,x,y⟩ := round_law _ _ _ _ _ _ _ _ l (back_law _ _ _ _ _ g)
  exact anchor_law _ _ _ _ _ _ _ _ _ _ (affordable e) h d x y

theorem witness_law : WitnessLaw := by
  have h : Possible blank SixTwos := by
    apply (exact_law _ _).mp
    rfl
  have d : Possible blank NewPeak := by
    apply (exact_law _ _).mp
    rfl
  have ne : ¬ ExactMail blank SixTwos blank NewPeak :=
    fun p => (by decide : SixTwos.length ≠ NewPeak.length) (List.Perm.length_eq p.2)
  refine ⟨h,d,ne,?_,?_,?_⟩
  · exact ⟨0,1,Nat.le_refl _,same_law _ _ _ (List.Perm.refl _),[3],[2],
      Nat.le_refl _,Nat.le_refl _,by apply (equality_law _ _).mp;rfl⟩
  · exact ⟨0,1,Nat.le_refl _,same_law _ _ _ (List.Perm.refl _),[3],[2],
      Nat.le_refl _,Nat.le_refl _,by apply (equality_law _ _).mp;rfl⟩
  · exact ⟨0,1,Nat.le_refl _,same_law _ _ _ (List.Perm.refl _),[4],[],
      Nat.le_refl _,Nat.zero_le _,by apply (equality_law _ _).mp;rfl⟩

theorem sharp_law : SharpLaw := by
  intro a b
  change Rival a b ↔ 3≤a+b
  constructor
  · rintro ⟨u,v,w,t,p,q,h,d,ne,x,y⟩
    have m := round_law _ _ _ _ _ _ _ _ x (back_law _ _ _ _ _ y)
    have f : ¬ a+b≤2 := fun e => ne (distance_law _ _ _ _ h d (trip_law _ _ _ _ _ _ e m))
    omega
  intro enough
  obtain ⟨h,d,ne,x,y,z⟩ := witness_law
  have xy := round_law _ _ _ _ _ _ _ _ x y
  have yz := round_law _ _ _ _ _ _ _ _ y z
  have xyz := round_law _ _ _ _ _ _ _ _ xy z
  have stay (v : Row) : Trip 0 blank v blank v :=
    ⟨0,0,Nat.le_refl _,same_law _ _ _ (List.Perm.refl _),same_law _ _ _ (List.Perm.refl _)⟩
  refine ⟨blank,SixTwos,blank,NewPeak,blank,?_⟩
  rcases (show a=0 ∨ a=1 ∨ a=2 ∨ 3≤a by omega) with a0|a1|a2|a3
  · exact ⟨SixTwos,h,d,ne,trip_law _ _ _ _ _ _ (Nat.zero_le _) (stay _),
      trip_law _ _ _ _ _ _ (show 3≤b by omega) (back_law _ _ _ _ _ xyz)⟩
  · exact ⟨AfterOne,h,d,ne,trip_law _ _ _ _ _ _ (show 1≤a by omega) x,
      trip_law _ _ _ _ _ _ (show 2≤b by omega) (back_law _ _ _ _ _ yz)⟩
  · exact ⟨AfterTwo,h,d,ne,trip_law _ _ _ _ _ _ (show 2≤a by omega) xy,
      trip_law _ _ _ _ _ _ (show 1≤b by omega) (back_law _ _ _ _ _ z)⟩
  · exact ⟨NewPeak,h,d,ne,trip_law _ _ _ _ _ _ a3 xyz,
      trip_law _ _ _ _ _ _ (Nat.zero_le _) (stay _)⟩

theorem erase_law : EraseLaw := by
  rintro k u v w t ⟨p,q,e,f,g⟩
  exact ⟨p.length,q.length,e,
    ⟨[],p,Nat.zero_le _,Nat.le_refl _,by simpa only [unite,List.append_nil] using f⟩,
    ⟨[],q,Nat.zero_le _,Nat.le_refl _,by simpa only [unite,List.append_nil] using g⟩⟩

end LostSlip
