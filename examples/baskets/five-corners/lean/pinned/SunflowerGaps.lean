namespace SunflowerGaps

abbrev Zed := Int
abbrev Spot := Int × Int
abbrev Field := List Spot
abbrev Mask := Spot → Bool
def allN (p : Nat → Prop) := ∀ i,p i
def allZ (p : Zed → Prop) := ∀ i,p i
def allP (p : Spot → Prop) := ∀ i,p i
def allS (p : Field → Prop) := ∀ i,p i
def allM (p : Mask → Prop) := ∀ i,p i
def someZ (p : Zed → Prop) := ∃ i,p i
def someP (p : Spot → Prop) := ∃ i,p i
def both (p q : Prop) := p ∧ q
def either (p q : Prop) := p ∨ q
def imp (p q : Prop) := p → q
def iffP (p q : Prop) := p ↔ q
def deny (p : Prop) := ¬ p
def same (p q : Nat) := p=q
def below (p q : Nat) := p≤q
def plus (p q : Nat) := p+q
def cut (p q : Nat) := p-q
def eqZ (p q : Zed) := p=q
def addZ (p q : Zed) := p+q
def subZ (p q : Zed) := p-q
def mulZ (p q : Zed) := p*q
def mag (v : Zed) : Zed := v.natAbs
def sizeZ (v : Zed) := v.natAbs
def castZ (n : Nat) : Zed := n
def zz : Zed := 0
def smaller (x y : Zed) := decide (x≤y)
def disk (x y r : Nat) := decide (x*x+y*y≤r*r)
def pairLe (x y a b : Nat) := decide (x*x+y*y≤a*a+b*b)
def yes (x : Bool) := x=true
def andB (x y : Bool) := x && y
def eqb (x y : Nat) := decide (x=y)
def leb (x y : Nat) := decide (x≤y)
def xx (p : Spot) := p.1
def yy (p : Spot) := p.2
def member (l : Field) (p : Spot) := p ∈ l
def every (l : Field) (m : Mask) := l.all m
def lengthOf (l : Field) := l.length
def hits (l : Field) (m : Mask) := (l.filter m).length
def verdict (b c : Bool) : Nat := if b then (if c then 3 else 1) else (if c then 2 else 0)
def tri (l : Field) (p : Spot → Spot → Spot → Prop) :=
  ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, p a b c
def afterOne (m : Spot → Spot → Bool) (k : Nat) : Field → Bool
  | [] => true
  | b::r => decide (hits r (m b) ≤ k) && afterOne m k r
def afterTwo (m : Spot → Spot → Spot → Bool) (k : Nat) : Field → Bool
  | [] => true
  | a::r => afterOne (m a) k r && afterTwo m k r
def origin : Spot := (0,0)
def solo (p : Spot) : Field := [p]
def duet (p q : Spot) : Field := [p,q]
def bare : Field := []
def yesN : Nat := 1
def two : Nat := 2
def noneN : Nat := 0

def Admits : Mask → Field → Prop :=
fun m l => yes (every l m)

def Only : Mask → Mask → Field → Prop :=
fun m s l => both (Admits m l) (deny (Admits s l))

def Answer : Mask → Mask → Field → Nat :=
fun m s l => verdict (every l m) (every l s)

def Disjoint : Mask → Mask → Prop :=
fun m s => allP (fun p => imp (yes (m p)) (deny (yes (s p))))

def Separable : Mask → Mask → Prop :=
fun m s => allS (fun l => imp (deny (same (lengthOf l) noneN))
  (deny (both (Admits m l) (Admits s l))))

def Lens : Nat → Nat → Nat → Mask :=
fun r a e p => disk (plus a (cut (sizeZ (xx p)) e)) (cut (sizeZ (yy p)) e) r

def Seam : Nat → Nat → Mask :=
fun a e p => andB (leb (sizeZ (xx p)) (plus a e)) (leb (sizeZ (yy p)) e)

def ClosedBy : Nat → Nat → Nat → Mask :=
fun r a d p => andB (Seam a noneN p) (pairLe (sizeZ (xx p)) r d a)

def Nested : Mask → Mask → Prop :=
fun s m => allP (fun p => imp (yes (s p)) (yes (m p)))

def Xdiff : Spot → Spot → Zed :=
fun a b => subZ (xx b) (xx a)

def Ydiff : Spot → Spot → Zed :=
fun a b => subZ (yy b) (yy a)

def Area : Spot → Spot → Spot → Zed :=
fun a b c => subZ (mulZ (Xdiff a b) (Ydiff a c)) (mulZ (Ydiff a b) (Xdiff a c))

def Room : Spot → Spot → Spot → Zed :=
fun a b c => addZ (addZ (mag (Xdiff a b)) (mag (Xdiff a c)))
  (addZ (mag (Ydiff a b)) (mag (Ydiff a c)))

def Near : Nat → Spot → Spot → Spot → Bool :=
fun w a b c => smaller (mag (Area a b c)) (mulZ (castZ w) (Room a b c))

def Norm : Zed → Zed → Zed :=
fun u v => addZ (mag u) (mag v)

def Proper : Zed → Zed → Prop :=
fun u v => deny (eqZ (Norm u v) zz)

def Dot : Zed → Zed → Spot → Zed :=
fun u v p => addZ (mulZ u (xx p)) (mulZ v (yy p))

def Band : Nat → Zed → Zed → Zed → Mask :=
fun w u v h p => smaller (mag (subZ (addZ (Dot u v p) (Dot u v p)) h))
  (mulZ (castZ w) (Norm u v))

def AnyLine : Field → Prop :=
fun l => someZ (fun u => someZ (fun v => someZ (fun h =>
  both (Proper u v) (Admits (Band noneN u v h) l))))

def Flat : Field → Prop :=
fun l => tri l (fun a b c => eqZ (Area a b c) zz)

def Breaks : Field → Prop :=
fun l => someP (fun a => someP (fun b => someP (fun c =>
  both (member l a) (both (member l b) (both (member l c) (deny (eqZ (Area a b c) zz)))))))

def Scan : Nat → Nat → Field → Bool :=
fun w k l => afterTwo (Near w) k l

def Ceiling : Nat → Field → Nat → Prop :=
fun w l n => allZ (fun u => allZ (fun v => allZ (fun h =>
  imp (Proper u v) (below (hits l (Band w u v h)) n))))

def Attains : Nat → Field → Nat → Prop :=
fun w l n => someZ (fun u => someZ (fun v => someZ (fun h =>
  both (Proper u v) (same (hits l (Band w u v h)) n))))

def CanExplain : Nat → Field → Nat → Prop :=
fun w l f => someZ (fun u => someZ (fun v => someZ (fun h =>
  both (Proper u v) (below (lengthOf l) (plus (hits l (Band w u v h)) f)))))

def SupportLaw : Prop :=
allM (fun m => allS (fun l => 
  iffP (Admits m l) (allP (fun p => imp (member l p) (yes (m p))))))

def MeetingLaw : Prop :=
allM (fun m => allM (fun s => allS (fun l => 
  iffP (same (Answer m s l) yesN) (Only m s l))))

def SplittingLaw : Prop :=
allM (fun m => allM (fun s => allS (fun l => 
  iffP (same (Answer m s l) two) (Only s m l))))

def TiedLaw : Prop :=
allM (fun m => allM (fun s => allS (fun l => 
  iffP (same (Answer m s l) (plus yesN two)) (both (Admits m l) (Admits s l)))))

def OutsideLaw : Prop :=
allM (fun m => allM (fun s => allS (fun l => 
  iffP (same (Answer m s l) noneN) (both (deny (Admits m l)) (deny (Admits s l))))))

def SilenceLaw : Prop :=
allM (fun m => allM (fun s => 
  same (Answer m s bare) (plus yesN two)))

def UniversalLaw : Prop :=
allM (fun m => allM (fun s => 
  iffP (Separable m s) (Disjoint m s)))

def CenterLaw : Prop :=
allN (fun r => allN (fun a => allN (fun e => 
  imp (below a r) (same (Answer (Lens r a e) (Seam a e) (solo origin)) (plus yesN two)))))

def HalfLaw : Prop :=
allN (fun r => allN (fun a => allN (fun e => 
  iffP (Nested (Seam a e) (Lens r a e)) (below (plus a a) r))))

def NoSplitOnlyLaw : Prop :=
allN (fun r => allN (fun a => allN (fun e => 
  iffP (allS (fun l => deny (Only (Seam a e) (Lens r a e) l))) (below (plus a a) r))))

def PinchLaw : Prop :=
allN (fun r => allN (fun a => allN (fun d => 
  iffP (someP (fun p => yes (ClosedBy r a d p))) (yes (pairLe noneN r d a)))))

def CompleteLaw : Prop :=
allN (fun r => allN (fun a => allP (fun p => 
  iffP (yes (ClosedBy r a r p)) (yes (Seam a noneN p)))))

def StripLaw : Prop :=
allN (fun w => allZ (fun u => allZ (fun v => allZ (fun h => allP (fun p => allP (fun q => allP (fun z => 
  imp (Proper u v) (imp (yes (Band w u v h p)) (imp (yes (Band w u v h q))
    (imp (yes (Band w u v h z)) (yes (Near w p q z))))))))))))

def LineLaw : Prop :=
allS (fun l => 
  iffP (AnyLine l) (Flat l))

def TriangleLaw : Prop :=
allS (fun l => 
  iffP (deny (AnyLine l)) (Breaks l))

def TwoLaw : Prop :=
allP (fun p => allP (fun q => 
  AnyLine (duet p q)))

def UnframedLaw : Prop :=
allM (fun m => allS (fun l => 
  iffP (both (Admits m l) (deny (AnyLine l))) (both (Admits m l) (Breaks l))))

def BoundLaw : Prop :=
allN (fun w => allN (fun n => allS (fun l => 
  imp (yes (Scan w n l)) (Ceiling w l (plus n two)))))

def ThresholdLaw : Prop :=
allN (fun w => allS (fun l => allN (fun n => allN (fun f => 
  imp (Ceiling w l n) (imp (Attains w l n)
    (iffP (CanExplain w l f) (below (lengthOf l) (plus n f))))))))

theorem support_law : SupportLaw := by
  intro m l
  exact List.all_eq_true

theorem meeting_law : MeetingLaw := by
  intro m s l
  unfold Answer same iffP Only both deny Admits yes
  cases every l m <;> cases every l s <;> decide

theorem splitting_law : SplittingLaw := by
  intro m s l
  unfold Answer same iffP Only both deny Admits yes
  cases every l m <;> cases every l s <;> decide

theorem tied_law : TiedLaw := by
  intro m s l
  unfold Answer same iffP both Admits yes
  cases every l m <;> cases every l s <;> decide

theorem outside_law : OutsideLaw := by
  intro m s l
  unfold Answer same iffP both deny Admits yes
  cases every l m <;> cases every l s <;> decide

theorem silence_law : SilenceLaw := by
  intro m s
  rfl

theorem universal_law : UniversalLaw := by
  intro m s
  constructor
  · intro h p hm hs
    apply h (solo p) (show 1 ≠ 0 by decide)
    exact ⟨by simpa [Admits,yes,every,solo] using hm,by simpa [Admits,yes,every,solo] using hs⟩
  · intro h l hn pair
    cases l with
    | nil => exact hn rfl
    | cons p ps =>
      exact h p ((support_law _ _).mp pair.1 p (List.mem_cons_self ..))
        ((support_law _ _).mp pair.2 p (List.mem_cons_self ..))

private theorem square_order (a b : Nat) : a*a ≤ b*b ↔ a ≤ b := by
  constructor
  · intro h
    by_cases hab : a ≤ b
    · exact hab
    · have ha : a > 0 := by omega
      exact Nat.le_of_mul_le_mul_right
        (Nat.le_trans h (Nat.mul_le_mul_left b (by omega : b ≤ a))) ha
  · exact fun h => Nat.mul_le_mul h h

private theorem one_point (m : Mask) (p : Spot) : Admits m (solo p) ↔ yes (m p) := by
  simp [Admits, yes, every, solo]

theorem center_law : CenterLaw := by
  intro r a e h
  apply (tied_law _ _ _).mpr
  constructor
  · rw [one_point]
    simpa [yes,Lens,disk,plus,cut,sizeZ,xx,yy,origin] using (square_order a r).mpr h
  · rw [one_point]
    simp [yes,Seam,andB,leb,plus,xx,yy,origin,sizeZ]

theorem half_law : HalfLaw := by
  intro r a e
  constructor
  · intro h
    let p : Spot := (Int.ofNat (a+e),0)
    have px : sizeZ (xx p) = a+e := rfl
    have py : sizeZ (yy p) = 0 := rfl
    have hs : yes (Seam a e p) := by simp [Seam,yes,leb,andB,plus,px,py]
    have hm := h p hs
    apply (square_order _ _).mp
    simpa [Lens,yes,disk,plus,cut,px,py] using hm
  · intro h p hs
    simp [yes,Seam,andB,leb,plus] at hs
    unfold yes Lens disk cut plus
    apply decide_eq_true
    have eq : sizeZ (yy p) - e = 0 := by omega
    rw [eq,Nat.mul_zero,Nat.add_zero]
    apply (square_order _ _).mpr
    change a+a ≤ r at h
    have hxx := of_decide_eq_true hs.1
    omega

theorem no_split_only_law : NoSplitOnlyLaw := by
  intro r a e
  constructor
  · intro h
    apply (half_law _ _ _).mp
    intro p hs
    by_cases hL : yes (Lens r a e p)
    · exact hL
    · exact False.elim (h (solo p) ⟨(one_point _ _).mpr hs,fun f => hL ((one_point _ _).mp f)⟩)
  · rintro h l ⟨s,m⟩
    exact m ((support_law _ _).mpr (fun p hp =>
      (half_law _ _ _).mpr h p ((support_law _ _).mp s p hp)))

theorem pinch_law : PinchLaw := by
  intro r a d
  constructor
  · rintro ⟨p,h⟩
    simp only [ClosedBy,andB,yes,Bool.and_eq_true,pairLe,decide_eq_true_eq] at h
    unfold yes pairLe noneN
    apply decide_eq_true
    omega
  · intro h
    refine ⟨origin,?_⟩
    change yes (ClosedBy r a d origin)
    unfold yes ClosedBy andB
    rw [Bool.and_eq_true]
    exact ⟨by simp [Seam,andB,leb,sizeZ,xx,yy,origin,noneN],h⟩

theorem complete_law : CompleteLaw := by
  intro r a p
  unfold ClosedBy yes andB
  rw [Bool.and_eq_true]
  constructor
  · exact And.left
  · intro h
    refine ⟨h,?_⟩
    simp [Seam,andB,leb,noneN,plus] at h
    have := (square_order _ _).mpr (of_decide_eq_true h.1)
    unfold pairLe
    apply decide_eq_true
    omega

private theorem in_band (w : Nat) (u v h : Zed) (p : Spot) :
    yes (Band w u v h p) ↔
    (Dot u v p + Dot u v p - h).natAbs ≤ w*(u.natAbs+v.natAbs) := by
  unfold yes Band smaller
  rw [decide_eq_true_eq]
  unfold mulZ castZ Norm addZ subZ mag
  rw [← Int.natCast_add,← Int.natCast_mul,Int.ofNat_le]

private theorem near_limit (w : Nat) (a b c : Spot) :
    yes (Near w a b c) ↔ (Area a b c).natAbs ≤
      w*(((Xdiff a b).natAbs+(Xdiff a c).natAbs)+((Ydiff a b).natAbs+(Ydiff a c).natAbs)) := by
  unfold yes Near smaller
  rw [decide_eq_true_eq]
  unfold mulZ castZ Room addZ mag
  rw [← Int.natCast_add,← Int.natCast_add,← Int.natCast_add,← Int.natCast_mul,Int.ofNat_le]

private theorem shift {w : Nat} {u v h : Zed} {p q : Spot}
    (a : yes (Band w u v h p)) (b : yes (Band w u v h q)) :
    (Dot u v q - Dot u v p).natAbs ≤ w*(u.natAbs+v.natAbs) := by
  have ap := (in_band _ _ _ _ _).mp a
  have bp := (in_band _ _ _ _ _).mp b
  have le := Int.natAbs_sub_le (Dot u v q+Dot u v q-h) (Dot u v p+Dot u v p-h)
  have e : (Dot u v q+Dot u v q-h)-(Dot u v p+Dot u v p-h) =
      2*(Dot u v q-Dot u v p) := by grind
  rw [e,Int.natAbs_mul] at le
  change 2 * _ ≤ _ at le
  omega

private theorem component {a b : Int} {k : Nat} (ha : a.natAbs ≤ k) (hb : b.natAbs ≤ k) (x y : Int) :
    (a*x-b*y).natAbs ≤ k*(x.natAbs+y.natAbs) := by
  apply Nat.le_trans (Int.natAbs_sub_le _ _)
  rw [Int.natAbs_mul,Int.natAbs_mul,Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ ha) (Nat.mul_le_mul_right _ hb)

theorem strip_law : StripLaw := by
  intro w u v h p q z good hp hq hz
  have h1 := shift hp hq
  have h2 := shift hp hz
  have hu : u * Area p q z =
      (Dot u v q - Dot u v p)*Ydiff p z - (Dot u v z - Dot u v p)*Ydiff p q := by
    unfold Area Xdiff Ydiff Dot subZ mulZ addZ
    grind
  have hv : v * Area p q z =
      (Dot u v z - Dot u v p)*Xdiff p q - (Dot u v q - Dot u v p)*Xdiff p z := by
    unfold Area Xdiff Ydiff Dot subZ mulZ addZ
    grind
  have bu := component h1 h2 (Ydiff p z) (Ydiff p q)
  have bv := component h2 h1 (Xdiff p q) (Xdiff p z)
  rw [← hu,Int.natAbs_mul,Nat.add_comm (Ydiff p z).natAbs] at bu
  rw [← hv,Int.natAbs_mul] at bv
  have pos : 0 < u.natAbs+v.natAbs := by
    apply Nat.pos_of_ne_zero
    intro he
    apply good
    change (u.natAbs : Int) + (v.natAbs : Int) = 0
    rw [← Int.natCast_add,he]
    rfl
  apply (near_limit _ _ _ _).mpr
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.add_mul,← Nat.mul_assoc,Nat.mul_comm (u.natAbs+v.natAbs) w,Nat.mul_add]
  omega

private theorem unit_line {u v : Int} (p : Spot) (a : Spot) :
    yes (Band noneN u v (Dot u v a + Dot u v a) p) ↔ Dot u v p = Dot u v a := by
  rw [in_band]
  simp only [noneN,Nat.zero_mul,Nat.le_zero,Int.natAbs_eq_zero]
  grind

private theorem through (a b : Spot) {p : Spot} (d : eqZ (Area a b p) zz) :
    Dot (Ydiff a b) (-Xdiff a b) p = Dot (Ydiff a b) (-Xdiff a b) a := by
  unfold eqZ Area zz Xdiff Ydiff subZ mulZ at d
  unfold Dot Xdiff Ydiff subZ mulZ addZ
  grind

private theorem usable (a b : Spot) (h : a ≠ b) : Proper (Ydiff a b) (-Xdiff a b) := by
  intro e
  change ((Ydiff a b).natAbs : Int) + ((-Xdiff a b).natAbs : Int) = 0 at e
  rw [← Int.natCast_add,Int.natAbs_neg] at e
  have hy : Ydiff a b = 0 := Int.natAbs_eq_zero.mp (by omega)
  have hx : Xdiff a b = 0 := Int.natAbs_eq_zero.mp (by omega)
  unfold Xdiff xx subZ at hx
  unfold Ydiff yy subZ at hy
  apply h
  exact Prod.ext (by grind) (by grind)

theorem line_law : LineLaw := by
  intro l
  constructor
  · rintro ⟨u,v,h,g,p⟩ a ha b hb c hc
    have m := (support_law _ _).mp p
    have eq := (near_limit _ _ _ _).mp (strip_law _ _ _ _ _ _ _ g (m a ha) (m b hb) (m c hc))
    simp only [noneN,Nat.zero_mul,Nat.le_zero,Int.natAbs_eq_zero] at eq
    exact eq
  · intro flat
    by_cases pair : ∃ a ∈ l, ∃ b ∈ l, a ≠ b
    · obtain ⟨a,ha,b,hb,h⟩ := pair
      let u := Ydiff a b
      let v := -Xdiff a b
      refine ⟨u,v,Dot u v a + Dot u v a,usable a b h,(support_law _ _).mpr ?_⟩
      intro c hc
      exact (unit_line c a).mpr (through a b (flat a ha b hb c hc))
    · let a := l.headD origin
      refine ⟨1,0,Dot 1 0 a + Dot 1 0 a,?_,(support_law _ _).mpr ?_⟩
      · exact (show (1 : Int) ≠ 0 by decide)
      · intro c hc
        have ha : a ∈ l := by
          cases l with
          | nil => cases hc
          | cons p ps => exact List.mem_cons_self ..
        have eq : c = a := by
          apply Classical.byContradiction
          intro ne
          exact pair ⟨c,hc,a,ha,ne⟩
        exact (unit_line c a).mpr (congrArg (Dot 1 0) eq)

theorem triangle_law : TriangleLaw := by
  intro l
  constructor
  · intro absent
    apply Classical.byContradiction
    intro h
    apply absent
    apply (line_law l).mpr
    intro a ha b hb c hc
    apply Classical.byContradiction
    intro e
    exact h ⟨a,b,c,ha,hb,hc,e⟩
  · rintro ⟨a,b,c,ha,hb,hc,e⟩ line
    exact e ((line_law l).mp line a ha b hb c hc)

theorem two_law : TwoLaw := by
  intro p q
  apply (line_law _).mpr
  intro a ha b hb c hc
  simp only [duet,List.mem_cons] at ha hb hc
  unfold eqZ Area Xdiff Ydiff subZ mulZ zz
  grind

theorem unframed_law : UnframedLaw := by
  intro m l
  exact ⟨fun h => ⟨h.1,(triangle_law l).mp h.2⟩,fun h => ⟨h.1,(triangle_law l).mpr h.2⟩⟩

private theorem count_mono (p q : Mask) (h : ∀ z, p z=true → q z=true) (l : Field) :
    hits l p ≤ hits l q := by
  unfold hits
  induction l with
  | nil => exact Nat.le_refl _
  | cons b r ih =>
    simp only [List.filter_cons]
    by_cases e : p b=true
    · simp only [e,h b e,ite_true,List.length_cons]
      omega
    · simp only [e, Bool.false_eq_true, ite_false]
      split
      · rw [List.length_cons]; omega
      · exact ih

private theorem lead {w k : Nat} {l : Field} {m : Mask} {a : Spot}
    (cover : ∀ b z, m b=true → m z=true → Near w a b z=true)
    (test : afterOne (Near w a) k l = true) :
    hits l m ≤ k+1 := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons b r ih =>
    rw [afterOne,Bool.and_eq_true] at test
    simp only [hits,List.filter_cons]
    split
    · rename_i e
      exact Nat.succ_le_succ (Nat.le_trans (count_mono _ _ (cover b · e) r)
        (of_decide_eq_true test.1))
    · exact ih test.2

theorem bound_law : BoundLaw := by
  intro w n l test u v h g
  change afterTwo (Near w) n l = true at test
  induction l with
  | nil => exact Nat.zero_le _
  | cons a r ih =>
    rw [afterTwo,Bool.and_eq_true] at test
    unfold below hits
    rw [List.filter_cons]
    split
    · rename_i e
      exact Nat.succ_le_succ (lead (m:=Band w u v h)
        (fun b z => strip_law w u v h a b z g e) test.1)
    · exact ih test.2

theorem threshold_law : ThresholdLaw := by
  intro w l n f cap tight
  constructor
  · rintro ⟨u,v,h,g,le⟩
    exact Nat.le_trans le (Nat.add_le_add_right (cap u v h g) f)
  · intro le
    obtain ⟨u,v,h,g,e⟩ := tight
    exact ⟨u,v,h,g,by unfold same at e; rw [e]; exact le⟩


end SunflowerGaps
