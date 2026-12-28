import BentTrial
namespace GentleTurn
open SunflowerGaps OneBend BentTrial

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
def filterOn (l : Field) (m : Mask) := l.filter m
def allB (P : Bool → Prop) := ∀ b, P b
def someB (P : Bool → Prop) := ∃ b, P b
def eitherSign (b : Bool) (z : Zed) := if b then z else -z
def tag (b : Bool) (p q : Spot) := if b then p else q
def ltZ (x y : Zed) := x < y
def strict (x y : Zed) := decide (x < y)
def west : Spot := (-510,228)
def east : Spot := (623,-35)
def northQ : Spot := (131,80)
def steep : Zed := 1317
def slope : Zed := 395
def tripleSlope : Zed := 3
def kappa : Zed := 339815
def rho : Zed := 187389
def sevenN : Nat := 7
def threeN : Nat := 3
def farLeft : Zed := -509
def farRight : Zed := 622
def whole : Zed := 1

def Reach : Nat → Spot → Spot → Spot → Prop :=
fun d c a p => someP (fun z => both (Cell yesN d p z) (Segment c a z))

def Serves : Nat → Spot → Spot → Mask → Prop :=
fun d c a s => allP (fun p => imp (yes (s p)) (Reach d c a p))

def Away : Field :=
filterOn report (fun p => notB (inMask quartet p))

def Role : Nat → Spot → Spot → Spot → Prop :=
fun d c a b => both (positive d) (both (Arm c a) (both (Arm c b)
  (both (allP (fun p => imp (member quartet p) (Reach d c a p)))
    (someM (fun t => both (Serves d c b t) (below threeN (hits Away t)))))))

def Seven : Nat → Spot → Spot → Spot → Prop :=
fun d c a b => someM (fun m => both (Trace yesN d c a b m) (below sevenN (hits report m)))

def Side : Zed → Zed → Mask → Prop :=
fun u v t => allP (fun p => imp (yes (t p))
  (allP (fun q => imp (either (yes (t q)) (member quartet q)) (LowerEdge yesN u v p q))))

def Outer : Mask :=
fun p => orB (smaller (xx p) farLeft) (smaller farRight (xx p))

def Bias : Bool → Zed → Zed :=
fun s x => subZ (eitherSign s x) whole

def Test : Bool → Bool → Zed → Zed → Zed → Spot → Spot → Bool :=
fun i j r g h p q =>
  orB (smaller (addZ (mulZ r (Bias i (Xdiff q p))) (mulZ g (Bias j (Ydiff q p)))) zz)
      (strict (addZ (mulZ r (Bias i (Xdiff q p))) (mulZ h (Bias j (Ydiff q p)))) zz)

def Live : Bool → Bool → Zed → Zed → Zed → Field :=
fun i j r g h => filterOn Away (fun p => Test i j r g h p (tag i west east))

def Pair : Bool → Bool → Zed → Zed → Zed → Spot → Spot → Bool :=
fun i j r g h p q => andB (Test i j r g h p q) (Test i j r g h q p)

def NoTriple : (Spot → Spot → Bool) → Field → Bool :=
fun ok xs => allLater (fun p =>
  allLater (fun q l => orB (notB (ok p q))
    (every l (fun z => notB (andB (ok p z) (ok q z)))))) xs

def EmptyTriangle : Bool → Bool → Zed → Zed → Zed → Bool :=
fun i j r g h => NoTriple (Pair i j r g h) (Live i j r g h)

def Arc : Zed → Zed → Zed → Zed → Zed → Prop :=
fun u v r g h => both (ltZ zz u)
    (both (leZ (mulZ g u) (mulZ r v)) (ltZ (mulZ r v) (mulZ h u)))

def SplitSweep : Bool → Bool :=
fun i => andB (EmptyTriangle i i tripleSlope zz whole)
  (andB (EmptyTriangle i (notB i) steep zz slope)
    (andB (EmptyTriangle i (notB i) steep slope (double slope))
          (EmptyTriangle i (notB i) steep (double slope) (addZ (double slope) slope))))

def Product : Spot → Spot → Spot → Zed :=
fun c a b => addZ (mulZ (Xdiff c a) (Xdiff c b)) (mulZ (Ydiff c a) (Ydiff c b))

def AtLeast : Spot → Spot → Spot → Prop :=
fun c a b => both (ltZ zz (Product c a b))
  (leZ (mulZ rho (mag (Area c a b))) (mulZ kappa (Product c a b)))

def Equality : Spot → Spot → Spot → Prop :=
fun c a b => both (ltZ zz (Product c a b))
  (eqZ (mulZ rho (mag (Area c a b))) (mulZ kappa (Product c a b)))

def OrderLaw : Prop :=
allN (fun d => allP (fun c => allP (fun a => allP (fun b => 
  imp (Seven d c a b) (either (Role d c a b) (Role d c b a))))))

def CommonSideLaw : Prop :=
allN (fun d => allP (fun c => allP (fun a => allP (fun b => 
  imp (Role d c a b) (ltZ zz (mulZ (Xdiff c a) (Xdiff c b)))))))

def IntervalLaw : Prop :=
allZ (fun r => allZ (fun g => allZ (fun h => allZ (fun u => allZ (fun v => allZ (fun x => allZ (fun y => 
  imp (Arc u v r g h) (imp (ltZ zz r) (imp (leZ (addZ (mulZ u x) (mulZ v y)) zz)
  (either (leZ (addZ (mulZ r x) (mulZ g y)) zz) (ltZ (addZ (mulZ r x) (mulZ h y)) zz)))))))))))

def SweepLaw : Prop :=
allB (fun i => 
  yes (SplitSweep i))

def EdgeLaw : Prop :=
allN (fun d => allP (fun c => allP (fun a => allP (fun b => 
  imp (Role d c a b) (someM (fun t => both (below threeN (hits Away t))
   (either (Side (Ydiff c b) (negZ (Xdiff c b)) t) (Side (negZ (Ydiff c b)) (Xdiff c b) t))))))))

def LowerLaw : Prop :=
allN (fun d => allP (fun c => allP (fun a => allP (fun b => 
  imp (Seven d c a b) (AtLeast c a b)))))

def SharpLaw : Prop :=
someN (fun d => someP (fun c => someP (fun a => someP (fun b =>
  both (Seven d c a b) (Equality c a b)))))

private theorem assign {d : Nat} {c a b : Spot} {m : Mask}
    (h : Trace 1 d c a b m) (l : Field) :
    ∃ s t, Serves d c a s ∧ Serves d c b t ∧ Inside l m (Joint s t) := by
  classical
  let s : Mask := fun p => decide (Reach d c a p)
  let t : Mask := fun p => decide (Reach d c b p)
  refine ⟨s,t,fun _ e => of_decide_eq_true e,fun _ e => of_decide_eq_true e,?_⟩
  intro p _ hp
  obtain ⟨z,hz,i⟩ := h.2.2.2 p hp
  unfold yes Joint orB
  rw [Bool.or_eq_true]
  rcases i with ha|hb
  · exact Or.inl (decide_eq_true (show Reach d c a p from ⟨z,hz,ha⟩))
  · exact Or.inr (decide_eq_true (show Reach d c b p from ⟨z,hz,hb⟩))

private theorem lineOf {d : Nat} {c a : Spot} {s : Mask}
    (pos : positive d) (arm : Arm c a) (served : Serves d c a s) : OneLine 1 s := by
  obtain ⟨u,v,h,g,sub⟩ := arm_law 1 d c a pos arm
  refine ⟨u,v,h,g,?_⟩
  intro p hp
  obtain ⟨z,box,seg⟩ := served p hp
  exact sub p (box_law _ _ _ _ _ _ _ box seg.1)

private theorem reverse_inside (l : Field) (s t : Mask)
    (inside : Inside l s t) (ord : hits l t ≤ hits l s) : Inside l t s := by
  induction l with
  | nil => intro p hp; cases hp
  | cons p r ih =>
    have sub : Inside r s t := fun z hz => inside z (List.mem_cons_of_mem p hz)
    have le : hits r s ≤ hits r t := inclusion_law _ _ _ sub
    have e : s p = t p := by
      have hp := inside p (List.mem_cons_self ..)
      unfold hits at le ord
      unfold imp yes at hp
      cases a : s p <;> cases b : t p <;> simp [a,b] at hp ord ⊢
      omega
    have small : hits r t ≤ hits r s := by
      unfold hits at ord ⊢
      cases a : s p <;> simp [a,← e] at ord <;> exact ord
    intro z hz
    rcases List.mem_cons.mp hz with same|tail
    · subst z; exact fun h => e.symm ▸ h
    · exact ih sub small z tail

private theorem subtract_key (l : Field) (m s t k : Mask) (sub : Inside l s k)
    (bothHit : Inside l m (Joint s t)) :
    hits l m ≤ hits l k + hits (filterOn l (fun p => notB (k p))) t := by
  let remn : Mask := fun p => t p && notB (k p)
  have z : Inside l m (Joint k remn) := by
    intro p hp hm
    have j := bothHit p hp hm
    have sk := sub p hp
    unfold Joint yes orB at j ⊢
    unfold yes at sk
    unfold remn notB
    cases e : k p <;> simp [e] at sk ⊢
    exact (Bool.or_eq_true _ _ ▸ j : s p=true ∨ t p=true).resolve_left sk
  have hm := inclusion_law _ _ _ z
  have joint := accounting_law l k remn
  unfold filterOn hits
  rw [List.filter_filter]
  change hits l m ≤ hits l k + hits l remn
  unfold below at hm
  unfold same plus at joint
  omega

private theorem group_role {d : Nat} {c a b : Spot} {m s t : Mask}
    (pos : positive d) (ha : Arm c a) (hb : Arm c b)
    (sa : Serves d c a s) (tb : Serves d c b t) (cov : Inside report m (Joint s t))
    (seven : 7 ≤ hits report m) (four : 4 ≤ hits report s) : Role d c a b := by
  have sub : Inside report s (inMask quartet) := by
    rcases scarce s (lineOf pos ha sa) with small|yesQ
    · change hits report s ≤ 3 at small; omega
    · exact yesQ
  have rev := reverse_inside _ _ _ sub (by rw [marked]; exact four)
  have incl : every quartet (inMask report) = true := by rfl
  refine ⟨pos,ha,hb,?_,t,tb,?_⟩
  · intro p hp
    have hr := List.all_eq_true.mp incl p hp
    exact sa p (rev p (show p ∈ report from of_decide_eq_true hr) (decide_eq_true (show p ∈ quartet from hp)))
  · have le := subtract_key _ _ _ _ _ sub cov
    rw [marked] at le
    change hits report m ≤ 4 + hits Away t at le
    change 3 ≤ hits Away t
    omega

theorem order_law : OrderLaw := by
  rintro d c a b ⟨m,tr,big⟩
  obtain ⟨s,t,sa,tb,cov⟩ := assign tr report
  obtain ⟨pos,ha,hb,_⟩ := tr
  change 7 ≤ hits report m at big
  by_cases h : 4 ≤ hits report s
  · exact Or.inl (group_role pos ha hb sa tb cov big h)
  have count := accounting_law report s t
  have le := inclusion_law _ _ _ cov
  unfold same plus at count
  unfold below at le
  have gt : 4 ≤ hits report t := by omega
  apply Or.inr
  apply group_role pos hb ha tb sa _ big gt
  intro p hp hm
  have z := cov p hp hm
  unfold yes Joint orB at z ⊢
  rw [Bool.or_comm]
  exact z

private theorem restrict_count {l : Field} {t k : Mask} (h : ∀ p, yes (t p) → yes (k p)) :
    hits (filterOn l k) t = hits l t := by
  unfold hits filterOn
  rw [List.filter_filter]
  have he : (fun x => t x && k x) = t := by
    funext x
    cases e : t x with
    | false => rfl
    | true => exact (h x e)
  rw [he]

private theorem between {d : Nat} {c b : Spot} {t : Mask} (pos : positive d)
    (arm : Arm c b) (sv : Serves d c b t) (many : 3 ≤ hits Away t) :
    ∃ p, yes (t p) ∧ -509 < xx p ∧ xx p < 622 := by
  apply Classical.byContradiction
  intro bad
  have sub : ∀ p, yes (t p) → yes (Outer p) := by
    intro p h
    by_cases e : xx p ≤ -509
    · simp [yes,Outer,orB,smaller,farLeft,e]
    · have f : 622 ≤ xx p := Int.le_of_not_gt (fun z => bad ⟨p,h,Int.lt_of_not_ge e,z⟩)
      simp [yes,Outer,orB,smaller,farRight,f]
  have check : yes (Scan 1 0 (filterOn Away Outer)) := by rfl
  have le : hits (filterOn Away Outer) t ≤ 2 :=
    single_law 1 _ _ _ (bound_law 1 0 _ check) (lineOf pos arm sv)
  rw [restrict_count sub] at le
  omega

private theorem x_range {d : Nat} {c a p : Spot} (h : Reach d c a p) :
    (xx c ≤ xx a → 2*xx c ≤ (d:Int)*(2*xx p+1)) ∧
    (xx a ≤ xx c → (d:Int)*(2*xx p-1) ≤ 2*xx c) := by
  obtain ⟨z,⟨box,_⟩,_,hx,_⟩ := h
  have e : (double ((d:Int)*xx p-xx z)).natAbs ≤ 1*d := Int.ofNat_le.mp box
  rw [Nat.one_mul] at e
  change (xx c ≤ xx z ∧ xx z ≤ xx a) ∨ (xx a ≤ xx z ∧ xx z ≤ xx c) at hx
  unfold double at e
  rw [Int.mul_add,Int.mul_sub,Int.mul_one,Int.mul_left_comm (d:Int) 2]
  omega

theorem common_side_law : CommonSideLaw := by
  rintro d c a b ⟨pos,_,hb,q,t,sv,many⟩
  obtain ⟨p,hp,l,r⟩ := between pos hb sv many
  have westX := x_range (q west (by simp [member,west,quartet]))
  have eastX := x_range (q east (by simp [member,east,quartet]))
  have midX := x_range (sv p hp)
  have hd : 0 < (d:Int) := Int.ofNat_lt.mpr pos
  have a1 : 2*xx west+1 < 2*xx p-1 := by
    change 2*(-510:Int)+1 < 2*xx p-1; omega
  have b1 : 2*xx p+1 < 2*xx east-1 := by
    change 2*xx p+1 < 2*(623:Int)-1; omega
  have al := Int.mul_lt_mul_of_pos_left a1 hd
  have br := Int.mul_lt_mul_of_pos_left b1 hd
  change 0 < (xx a-xx c)*(xx b-xx c)
  by_cases h : xx a ≤ xx c
  · have bound := eastX.2 h
    have high : xx b < xx c := Int.lt_of_not_ge (fun g =>
      (Int.not_lt_of_ge (Int.le_trans bound (midX.1 g))) br)
    have low : xx a < xx c := Int.lt_of_not_ge (fun g =>
      (Int.not_lt_of_ge (Int.le_trans (midX.2 (Int.le_of_lt high)) (westX.1 g))) al)
    exact Int.mul_pos_of_neg_of_neg (Int.sub_neg_of_lt low) (Int.sub_neg_of_lt high)
  · have low := Int.lt_of_not_ge h
    have high : xx c < xx b := Int.lt_of_not_ge (fun g =>
      (Int.not_lt_of_ge (Int.le_trans (midX.2 g) (westX.1 (Int.le_of_lt low)))) al)
    exact Int.mul_pos (Int.sub_pos_of_lt low) (Int.sub_pos_of_lt high)

theorem interval_law : IntervalLaw := by
  rintro r g h u v x y ⟨hu,low,high⟩ hr le
  change g*u ≤ r*v at low
  change u*x+v*y ≤ 0 at le
  change r*x+g*y ≤ 0 ∨ r*x+h*y < 0
  change 0 < u at hu
  change r*v < h*u at high
  change 0 < r at hr
  have a := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hr) le
  by_cases e : 0 ≤ y
  · have m := Int.mul_le_mul_of_nonneg_right low e
    left
    apply Int.le_of_mul_le_mul_left _ hu
    grind
  · have m := Int.mul_lt_mul_of_neg_right high (Int.lt_of_not_ge e)
    right
    apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt hu)
    grind

theorem sweep_law : SweepLaw := by
  intro i
  cases i <;> rfl

private theorem deviation71 {w d : Nat} (u v : Zed) {p r : Spot} (cell : Cell w d p r) :
    (2*((d:Int)*Dot u v p-Dot u v r)).natAbs ≤ w*d*(u.natAbs+v.natAbs) := by
  let X := double ((d:Int)*xx p-xx r)
  let Y := double ((d:Int)*yy p-yy r)
  have hx : X.natAbs ≤ w*d := Int.ofNat_le.mp cell.1
  have hy : Y.natAbs ≤ w*d := Int.ofNat_le.mp cell.2
  have eq : 2*((d:Int)*Dot u v p-Dot u v r) = u*X+v*Y := by
    unfold Dot addZ mulZ X Y double
    grind
  rw [eq]
  apply Nat.le_trans (Int.natAbs_add_le _ _)
  rw [Int.natAbs_mul,Int.natAbs_mul]
  exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_left _ hy))
    (Nat.le_of_eq (by grind))

private theorem projected71 {w d : Nat} (pos : positive d) {p r q s : Spot} {u v : Zed}
    (pr : Cell w d p r) (qs : Cell w d q s) (e : Dot u v r ≤ Dot u v s) :
    LowerEdge w u v p q := by
  have lo := Int.le_trans Int.le_natAbs (Int.ofNat_le.mpr (deviation71 u v pr))
  have hv := deviation71 u v qs
  rw [← Int.natAbs_neg] at hv
  have hi := Int.le_trans Int.le_natAbs (Int.ofNat_le.mpr hv)
  unfold LowerEdge leZ Norm addZ mulZ castZ mag
  have pd : 0 < (d:Int) := Int.ofNat_lt.mpr pos
  apply Int.le_of_mul_le_mul_left _ pd
  have eq : (d:Int) * (Dot u v q + (w:Int)*((u.natAbs:Int)+(v.natAbs:Int))) =
      d*Dot u v q + ((w*d*(u.natAbs+v.natAbs) : Nat):Int) := by
    simp only [Int.natCast_mul, Int.natCast_add]
    grind
  rw [eq]
  grind

private theorem side_of_arm {d : Nat} {c a b : Spot} {t : Mask} {u v : Zed}
    (pos : positive d) (ha : Arm c a)
    (q : ∀ p, member quartet p → Reach d c a p) (s : Serves d c b t)
    (same : ∀ z, Segment c b z → Dot u v z = Dot u v c)
    (side : Dot u v c ≤ Dot u v a) : Side u v t := by
  intro p hp r hr
  obtain ⟨x,bx,sx⟩ := s p hp
  rcases hr with tR|qR
  · obtain ⟨y,byy,sy⟩ := s r tR
    exact projected71 pos bx byy (Int.le_of_eq ((same _ sx).trans (same _ sy).symm))
  · obtain ⟨y,byy,sy⟩ := q r qR
    apply projected71 pos bx byy
    rw [same _ sx]
    exact half_plane_law _ _ _ _ _ ha sy side

theorem edge_law : EdgeLaw := by
  rintro d c a b ⟨pos,ha,_,q,t,s,many⟩
  refine ⟨t,many,?_⟩
  let x := Xdiff c b
  let y := Ydiff c b
  by_cases ok : Dot y (-x) c ≤ Dot y (-x) a
  · exact Or.inl (side_of_arm pos ha q s (fun _ h => h.1) ok)
  · have flip (z : Spot) : Dot (-y) x z = -Dot y (-x) z := by
      unfold Dot addZ mulZ
      grind
    right
    apply side_of_arm pos ha q s
    · intro z hz
      change Dot (-y) x z = Dot (-y) x c
      rw [flip,flip,show Dot y (-x) z = Dot y (-x) c from hz.1]
    · change Dot (-y) x c ≤ Dot (-y) x a
      rw [flip,flip]
      grind

private theorem triple_free {l : Field} {t : Mask} {ok : Spot → Spot → Bool}
    (test : allLater (fun p => allLater (fun q r =>
        orB (notB (ok p q)) (every r (fun z => notB (andB (ok p z) (ok q z)))))) l = true)
    (pair : ∀ p q, yes (t p) → yes (t q) → yes (ok p q)) :
    hits l t ≤ 2 := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons p l ih =>
    rw [allLater,Bool.and_eq_true] at test
    unfold hits
    rw [List.filter_cons]
    split
    · rename_i hp
      suffices small : hits l t ≤ 1 from Nat.succ_le_succ small
      have first := test.1
      clear test ih
      induction l with
      | nil => exact Nat.zero_le _
      | cons q l ih =>
        rw [allLater,Bool.and_eq_true] at first
        unfold hits
        rw [List.filter_cons]
        split
        · rename_i hq
          have pq : ok p q = true := pair p q hp hq
          have rule := first.1
          simp only [orB,notB,pq,Bool.not_true,Bool.false_or] at rule
          have none : ∀ z ∈ l, ¬ t z = true := by
            intro z hz tz
            have e := List.all_eq_true.mp rule z hz
            have pz : ok p z = true := pair p z hp tz
            have qz : ok q z = true := pair q z hq tz
            simp [andB,pz,qz] at e
          have empty : l.filter t = [] := List.filter_eq_nil_iff.mpr none
          rw [empty];exact Nat.le_refl _
        · exact ih first.2
    · exact ih test.2

private theorem as_sign (i : Bool) {u : Int} (pos : 0 ≤ u) :
    mag (eitherSign i u) = u := by
  cases i
  · change ((-u).natAbs : Int) = u
    rw [Int.natAbs_neg,Int.natAbs_of_nonneg pos]
  · exact Int.natAbs_of_nonneg pos

private theorem check_edge {i j : Bool} {u v r g h : Int} {p q : Spot}
    (hr : 0 < r) (hv : 0 ≤ v) (arc : Arc u v r g h)
    (le : LowerEdge 1 (eitherSign i u) (eitherSign j v) p q) :
    yes (Test i j r g h p q) := by
  have hu : 0 < u := arc.1
  have initial : leZ (addZ (mulZ u (Bias i (Xdiff q p))) (mulZ v (Bias j (Ydiff q p)))) zz := by
    unfold LowerEdge leZ Norm at le
    rw [as_sign i (Int.le_of_lt hu),as_sign j hv] at le
    unfold Dot addZ mulZ castZ at le
    unfold leZ Bias whole Xdiff Ydiff zz subZ addZ mulZ
    cases i <;> cases j <;> simp only [eitherSign,Bool.false_eq_true,ite_false,ite_true] at le ⊢ <;> grind
  have hyp := interval_law r g h u v _ _ arc hr initial
  unfold yes Test orB
  rw [Bool.or_eq_true]
  exact Or.elim hyp (fun x => Or.inl (decide_eq_true x)) (fun x => Or.inr (decide_eq_true x))

private theorem block {t : Mask} {i j : Bool} {u v r g h : Int}
    (many : 3 ≤ hits Away t) (hr : 0 < r) (hv : 0 ≤ v)
    (side : Side (eitherSign i u) (eitherSign j v) t)
    (tested : yes (EmptyTriangle i j r g h)) : ¬ Arc u v r g h := by
  intro arc
  have live : ∀ p, yes (t p) → yes (Test i j r g h p (tag i west east)) := by
    intro p hp
    apply check_edge hr hv arc
    apply side _ hp
    right
    cases i <;> simp [member,tag,west,east,quartet]
  have close : ∀ p q, yes (t p) → yes (t q) → yes (Pair i j r g h p q) := by
    intro p q hp hq
    unfold yes Pair andB
    rw [Bool.and_eq_true]
    exact ⟨check_edge hr hv arc (side p hp q (Or.inl hq)),
      check_edge hr hv arc (side q hq p (Or.inl hp))⟩
  have le : hits (Live i j r g h) t ≤ 2 := triple_free tested close
  unfold Live at le
  rw [restrict_count live] at le
  omega

private theorem second_slope {x y : Int} {t : Mask} (hx : 0 < x) (many : 3 ≤ hits Away t)
    (e : Side y (-x) t ∨ Side (-y) x t) : -3*x ≤ y ∧ 395*y ≤ 439*x := by
  have a (i : Bool) := sweep_law i
  simp only [yes,SplitSweep,andB,Bool.and_eq_true] at a
  constructor
  · by_cases good : -3*x ≤ y
    · exact good
    have arc : Arc (-y) x tripleSlope zz whole := by
      unfold Arc both ltZ leZ whole zz tripleSlope mulZ; grind
    exfalso
    rcases e with e|e
    · have f : Side (eitherSign false (-y)) (eitherSign false x) t := by
        simp [eitherSign,e]
      exact block many (by decide : (0:Int)<tripleSlope) (Int.le_of_lt hx) f (a false).1 arc
    · exact block (i:=true) (j:=true) (u:=-y) many (by decide : (0:Int)<tripleSlope)
        (Int.le_of_lt hx) e (a true).1 arc
  · by_cases good : 395*y ≤ 439*x
    · exact good
    exfalso
    have fail (i : Bool) (f : Side (eitherSign i y) (eitherSign (notB i) x) t) : False := by
      have chk := (a i).2
      have stop {g h : Zed} (s : EmptyTriangle i (notB i) steep g h = true) :
          ¬ Arc y x steep g h := block many (by decide : (0:Int)<steep) (Int.le_of_lt hx) f s
      have s1 := stop chk.1
      have s2 := stop chk.2.1
      have s3 := stop chk.2.2
      simp only [Arc,both,ltZ,leZ,zz,steep,slope,double,addZ,mulZ] at s1 s2 s3
      grind
    rcases e with e|e
    · exact fail true e
    · exact fail false e

private theorem along {d : Nat} {c a p q : Spot} (pos : positive d)
    (rp : Reach d c a p) (rq : Reach d c a q) :
    LowerEdge 1 (Ydiff c a) (-Xdiff c a) p q := by
  obtain ⟨z,hz,iz⟩ := rp
  obtain ⟨r,hr,ir⟩ := rq
  have t : Dot (Ydiff c a) (-Xdiff c a) z = Dot (Ydiff c a) (-Xdiff c a) c := iz.1
  have s : Dot (Ydiff c a) (-Xdiff c a) r = Dot (Ydiff c a) (-Xdiff c a) c := ir.1
  exact projected71 pos hz hr (Int.le_of_eq (t.trans s.symm))

private theorem first_slope {d : Nat} {c a : Spot} (pos : positive d)
    (q : ∀ p, member quartet p → Reach d c a p) :
    let x := Xdiff c a
    let y := Ydiff c a
    (0 < x → -149*x ≤ 640*y ∧ 5*y ≤ -x) ∧
    (x < 0 → -149*(-x) ≤ 640*(-y) ∧ 5*(-y) ≤ -(-x)) := by
  have w := q west (by simp [member,west,quartet])
  have e := q east (by simp [member,east,quartet])
  have n := q northQ (by simp [member,northQ,quartet])
  have wn := along pos w n
  have nw := along pos n w
  have ew := along pos e w
  have we := along pos w e
  let x := Xdiff c a
  let y := Ydiff c a
  have bySign : (y.natAbs:Int)=y ∨ (y.natAbs:Int) = -y := by omega
  have bxSign : ((-x).natAbs:Int)=x ∨ ((-x).natAbs:Int) = -x := by omega
  simp only [LowerEdge,leZ,Dot,Norm,addZ,mulZ,mag,castZ,xx,yy,west,east,northQ] at wn nw ew we
  dsimp only [x,y] at *
  grind

private theorem trade (x y z w : Int) (xpos : 0<x) (zpos : 0<z)
    (sq : -149*x ≤ 640*y ∧ 5*y ≤ -x) (st : -3*z ≤ w ∧ 395*w ≤ 439*z) :
    0 < x*z+y*w ∧ 187389*((x*w-y*z).natAbs:Int) ≤ 339815*(x*z+y*w) := by
  have lo : 0 ≤ 640*y+149*x := by omega
  have hi : 0 ≤ 439*z-395*w := by omega
  have hp : 0 ≤ 187389*x-339815*y := by omega
  have a := Int.mul_nonneg hi hp
  have b := Int.mul_nonneg lo (Int.le_of_lt zpos)
  have L : 187389*(x*w-y*z) ≤ 339815*(x*z+y*w) := by
    have h : 395*(339815*(x*z+y*w)-187389*(x*w-y*z)) =
        (439*z-395*w)*(187389*x-339815*y) + 348746*((640*y+149*x)*z) := by grind
    omega
  have h1 : 0 ≤ w+3*z := by omega
  have h2 : 0 ≤ 187389*x+339815*y := by omega
  have h3 : 0 < -222352*x-1206834*y := by omega
  have b1 := Int.mul_nonneg h1 h2
  have b2 := Int.mul_pos h3 zpos
  have R : -339815*(x*z+y*w) < 187389*(x*w-y*z) := by
    have h : 339815*(x*z+y*w)+187389*(x*w-y*z) =
        (w+3*z)*(187389*x+339815*y) + (-222352*x-1206834*y)*z := by grind
    omega
  omega

private theorem ordered {d : Nat} {c a b : Spot} (role : Role d c a b) : AtLeast c a b := by
  have sg := common_side_law _ _ _ _ role
  obtain ⟨t,many,second⟩ := edge_law _ _ _ _ role
  let x := Xdiff c a
  let y := Ydiff c a
  let z := Xdiff c b
  let w := Ydiff c b
  change 0 < x*z at sg
  have sq := first_slope role.1 role.2.2.2.1
  change (0 < x → -149*x ≤ 640*y ∧ 5*y ≤ -x) ∧
    (x < 0 → -149*(-x) ≤ 640*(-y) ∧ 5*(-y) ≤ -(-x)) at sq
  change Side w (-z) t ∨ Side (-w) z t at second
  change 0 < x*z+y*w ∧ 187389*((x*w-y*z).natAbs:Int) ≤ 339815*(x*z+y*w)
  by_cases h : 0 < x
  · have k : 0 < z := by
      by_cases e : z ≤ 0
      · exact False.elim ((Int.not_le_of_gt sg) (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt h) e))
      · exact Int.lt_of_not_ge e
    exact trade x y z w h k (sq.1 h) (second_slope k many second)
  · have k : z < 0 := by
      by_cases e : 0 ≤ z
      · exact False.elim ((Int.not_le_of_gt sg) (Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_not_gt h) e))
      · exact Int.lt_of_not_ge e
    have j : x < 0 := by
      by_cases e : x=0
      · rw [e,Int.zero_mul] at sg; exact False.elim ((Int.lt_irrefl _) sg)
      · grind
    have alt : Side (-w) (-(-z)) t ∨ Side (-(-w)) (-z) t := by
      rw [Int.neg_neg,Int.neg_neg]
      exact Or.symm second
    have le := trade (-x) (-y) (-z) (-w) (by grind) (by grind) (sq.2 j)
      (second_slope (by grind) many alt)
    simpa only [Int.neg_mul_neg] using le

theorem lower_law : LowerLaw := by
  intro d c a b h
  rcases order_law _ _ _ _ h with role|role
  · exact ordered role
  · have h' := ordered role
    have prod : Product c b a = Product c a b := by unfold Product addZ mulZ;grind
    have cross : Area c b a = -Area c a b := by unfold Area subZ mulZ;grind
    unfold AtLeast at h' ⊢
    unfold mag at h' ⊢
    rw [prod,cross,Int.natAbs_neg] at h'
    exact h'

def pivot : Spot := (81947685,-8409999)
def tipA : Spot := (-49467355,22185065)
def tipB : Spot := (23253055,-73642765)
def chosen : Field := quartet ++ [(239,-758),(363,-621),(635,-320)]

theorem count_seven : hits report (inMask chosen) = 7 := by rfl

theorem equality_at_corner : Equality pivot tipA tipB := by
  unfold Equality both eqZ ltZ
  decide

theorem reaches_seven : Seven 97090 pivot tipA tipB := by
  refine ⟨inMask chosen,⟨?_,?_,?_,?_⟩,Nat.le_of_eq count_seven.symm⟩
  · unfold positive;decide
  · unfold Arm Proper deny eqZ;decide
  · unfold Arm Proper deny eqZ;decide
  intro p hp
  simp [yes,inMask,chosen,quartet] at hp
  rcases hp with h|h|h|h|h|h|h <;> subst p
  · refine ⟨(-49467355,22185065),?_,Or.inl ?_⟩
    · unfold Cell both Within leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide
  · refine ⟨(-24178395,16297479),?_,Or.inl ?_⟩
    · unfold Cell both Within leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide
  · refine ⟨(12670245,7718655),?_,Or.inl ?_⟩
    · unfold Cell both Within leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide
  · refine ⟨(60483365,-3412837),?_,Or.inl ?_⟩
    · unfold Cell both Within leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide
  · refine ⟨(23253055,-73642765),?_,Or.inr ?_⟩
    · unfold Cell both Within leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide
  · refine ⟨(35255525,-60303311),?_,Or.inr ?_⟩
    · unfold Cell both Within leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide
  · refine ⟨(61603605,-31020255),?_,Or.inr ?_⟩
    · unfold Cell both Within leZ;decide
    · unfold Segment both OnLine eqZ inRange;decide

theorem sharp_law : SharpLaw := by
  exact ⟨97090,pivot,tipA,tipB,reaches_seven,equality_at_corner⟩


end GentleTurn
