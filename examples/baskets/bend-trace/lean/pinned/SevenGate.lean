import FiveCorners
namespace SevenGate
open SunflowerGaps OneBend BentTrial GentleTurn Clearance FiveCorners

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
def five : Zed := 5
def nine : Zed := 9
def scaleA : Zed := 1000
def leftA : Zed := 899
def rightA : Zed := 910

def NearTurn : Spot → Spot → Spot → Prop :=
fun c a b => leZ (mulZ nine (Product c a b)) (mulZ five (mag (Area c a b)))

def Pattern : Nat → Nat → Spot → Spot → Spot → Prop :=
fun d e c a b => both (allP (fun p => imp (member quartet p) (CoreHit d e c a p)))
  (both (CoreHit d e c b startB) (both (CoreHit d e c b middleB) (CoreHit d e c b finishB)))

def Rows : Mask → Prop :=
fun m => both (Inside report m (inMask chosen)) (Inside report (inMask chosen) m)

def Drop : Bool → Spot → Field :=
fun i p => filterOn (Live i (notB i) scaleA leftA rightA) (fun r => notB (inMask (solo p) r))

def LockTest : Bool → Spot → Bool :=
fun i p => NoTriple (Pair i (notB i) scaleA leftA rightA) (Drop i p)

def Large : Nat → Nat → Spot → Spot → Spot → Mask → Prop :=
fun d e c a b m => both (Track d e c a b m) (below sevenN (hits report m))

def GraphLaw : Prop :=
allB (fun i => both (yes (LockTest i startB)) (both (yes (LockTest i middleB)) (yes (LockTest i finishB))))

def OrientationLaw : Prop :=
allN (fun d => allN (fun e => allP (fun c => allP (fun a => allP (fun b =>
  imp (FieldFit d e c a b) (imp (NearTurn c a b)
   (either (Pattern d e c a b) (Pattern d e c b a))))))))

def RosterLaw : Prop :=
allN (fun d => allN (fun e => allP (fun c => allP (fun a => allP (fun b => allM (fun m =>
  imp (Large d e c a b m) (imp (NearTurn c a b) (Rows m))))))))

def PositiveLaw : Prop :=
allN (fun d => allN (fun e => allP (fun c => allP (fun a => allP (fun b =>
  imp (FieldFit d e c a b) (ltZ zz (Product c a b)))))))

theorem graph_law : GraphLaw := by
  intro i
  cases i <;> exact ⟨by rfl,by rfl,by rfl⟩

-- Private tools from the pinned GentleTurn and FiveCorners files.
private theorem outwards {d e : Nat} {c a p : Spot} (small : below e d)
    (hit : CoreHit d e c a p) : Reach d c a p := by
  obtain ⟨z,⟨x,y⟩,seg⟩ := hit
  refine ⟨z,⟨?_,?_⟩,seg⟩
  · exact Int.le_trans x (Int.ofNat_le.mpr (show e ≤ 1*d by rw [Nat.one_mul];exact small))
  · exact Int.le_trans y (Int.ofNat_le.mpr (show e ≤ 1*d by rw [Nat.one_mul];exact small))

private theorem loosen {d e : Nat} {c a : Spot} {s : Mask} (small : below e d)
    (sv : CoreSet d e c a s) : Serves d c a s :=
  fun p h => outwards small (sv p h)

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

private theorem direction {d : Nat} {c a b : Spot} {t : Mask} (pos : positive d)
    (ha : Arm c a) (q : ∀ p, member quartet p → Reach d c a p) (s : Serves d c b t) :
    Side (Ydiff c b) (-Xdiff c b) t ∨ Side (-Ydiff c b) (Xdiff c b) t := by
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


private theorem keep {i : Bool} {u v : Int} {t : Mask}
    (many : 3 ≤ hits Away t) (hv : 0 < v)
    (side : Side (eitherSign i u) (eitherSign (notB i) v) t)
    (arc : Arc u v scaleA leftA rightA) : Trio t := by
  have live : ∀ p, yes (t p) → yes (Test i (notB i) scaleA leftA rightA p (tag i west east)) := by
    intro p hp
    apply check_edge (by decide : (0:Int)<scaleA) (Int.le_of_lt hv) arc
    apply side _ hp
    right
    cases i <;> simp [member,tag,west,east,quartet]
  have pair : ∀ p q, yes (t p) → yes (t q) → yes (Pair i (notB i) scaleA leftA rightA p q) := by
    intro p q hp hq
    unfold yes Pair andB
    rw [Bool.and_eq_true]
    exact ⟨check_edge (by decide) (Int.le_of_lt hv) arc (side p hp q (Or.inl hq)),
      check_edge (by decide) (Int.le_of_lt hv) arc (side q hq p (Or.inl hp))⟩
  have need (p : Spot) (test : yes (LockTest i p)) : yes (t p) := by
    by_cases h : yes (t p)
    · exact h
    have ok : ∀ z, yes (t z) → yes (notB (inMask (solo p) z)) := by
      intro z hz
      have ne : z ≠ p := fun a => h (a ▸ hz)
      simp [yes,notB,inMask,solo,ne]
    have le : hits (Drop i p) t ≤ 2 := triple_free test pair
    unfold Drop Live at le
    rw [restrict_count ok,restrict_count live] at le
    omega
  obtain ⟨a,b,c⟩ := graph_law i
  exact ⟨need _ a,need _ b,need _ c⟩

private theorem arc_bound {x y z w : Int} (hx : 0<x) (hz : 0<z)
    (sq : -149*x ≤ 640*y ∧ 5*y ≤ -x) (st : -3*z ≤ w ∧ 395*w ≤ 439*z)
    (near : 9*(x*z+y*w) ≤ 5*((x*w-y*z).natAbs:Int)) :
    Arc w z scaleA leftA rightA := by
  have A : 0 < 32*(-y)-6*x := by omega
  have B : 0 < 319*x+1355*y := by omega
  have C : 0 < 5*x+9*y := by omega
  have E : 0 < 5*x-9*y := by omega
  have l := Int.mul_nonneg (show 0 ≤ w+3*z by omega) (Int.le_of_lt C)
  have n := Int.mul_pos A hz
  have neg : -(5*(x*w-y*z)) < 9*(x*z+y*w) := by grind
  have sign : ((x*w-y*z).natAbs:Int)=x*w-y*z ∨ ((x*w-y*z).natAbs:Int)= -(x*w-y*z) := by omega
  have good : 100*z < 91*w := by
    by_cases h : 91*w ≤ 100*z
    · have m := Int.mul_nonneg (Int.sub_nonneg_of_le h) (Int.le_of_lt E)
      have k := Int.mul_pos B hz
      grind
    · exact Int.lt_of_not_ge h
  unfold Arc both ltZ leZ scaleA leftA rightA zz mulZ
  grind

private theorem forward {x y z w : Int} {t : Mask} (hx : 0<x) (hz : 0<z)
    (sq : -149*x ≤ 640*y ∧ 5*y ≤ -x) (many : 3 ≤ hits Away t)
    (edge : Side w (-z) t ∨ Side (-w) z t)
    (near : 9*(x*z+y*w) ≤ 5*((x*w-y*z).natAbs:Int)) : Trio t := by
  have arc := arc_bound hx hz sq (second_slope hz many edge) near
  rcases edge with a|a
  · exact keep (i:=true) many hz a arc
  · exact keep (i:=false) many hz a arc

private theorem orderedNear {d e : Nat} {c a b : Spot} (ord : Ordered d e c a b)
    (near : NearTurn c a b) : Pattern d e c a b := by
  obtain ⟨pos,small,ha,hb,Q,t,sv,many⟩ := ord
  have relaxed := loosen small sv
  have q : ∀ p, member quartet p → Reach d c a p := fun p hp => outwards small (Q p hp)
  have role : Role d c a b := ⟨pos,ha,hb,q,t,relaxed,many⟩
  have sg := common_side_law _ _ _ _ role
  have edge := direction pos ha q relaxed
  have sq := first_slope pos q
  let x := Xdiff c a
  let y := Ydiff c a
  let z := Xdiff c b
  let w := Ydiff c b
  change 0 < x*z at sg
  change 9*(x*z+y*w) ≤ 5*((x*w-y*z).natAbs:Int) at near
  change (0 < x → -149*x ≤ 640*y ∧ 5*y ≤ -x) ∧
    (x < 0 → -149*(-x) ≤ 640*(-y) ∧ 5*(-y) ≤ -(-x)) at sq
  change Side w (-z) t ∨ Side (-w) z t at edge
  suffices tri : Trio t from ⟨Q,sv _ tri.1,sv _ tri.2.1,sv _ tri.2.2⟩
  by_cases h : 0 < x
  · have k : 0 < z := by
      by_cases e : z ≤ 0
      · exact False.elim ((Int.not_le_of_gt sg) (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt h) e))
      · exact Int.lt_of_not_ge e
    exact forward h k (sq.1 h) many edge near
  · have k : z < 0 := by
      by_cases e : 0 ≤ z
      · exact False.elim ((Int.not_le_of_gt sg) (Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_not_gt h) e))
      · exact Int.lt_of_not_ge e
    have j : x < 0 := by
      by_cases e : x=0
      · rw [e,Int.zero_mul] at sg;exact False.elim ((Int.lt_irrefl _) sg)
      · grind
    have alt : Side (-w) (-(-z)) t ∨ Side (-(-w)) (-z) t := by
      rw [Int.neg_neg,Int.neg_neg]
      exact Or.symm edge
    apply forward (x:=-x) (y:=-y) (z:=-z) (w:=-w) (by grind) (by grind) (sq.2 j) many alt
    simpa only [Int.neg_mul_neg] using near

theorem orientation_law : OrientationLaw := by
  intro d e c a b h near
  rcases assignment_law _ _ _ _ _ h with q|q
  · exact Or.inl (orderedNear q near)
  · have prod : Product c b a = Product c a b := by unfold Product addZ mulZ;grind
    have det : Area c b a = -Area c a b := by unfold Area subZ mulZ;grind
    right
    apply orderedNear q
    unfold NearTurn mag
    rw [prod,det,Int.natAbs_neg]
    exact near

private theorem relax {d e : Nat} {c a b : Spot} {m : Mask}
    (tr : Track d e c a b m) : Trace 1 d c a b m := by
  obtain ⟨pos,small,ha,hb,hit⟩ := tr
  refine ⟨pos,ha,hb,?_⟩
  intro p hp
  obtain ⟨z,⟨x,y⟩,seg⟩ := hit p hp
  have le : (e:Int) ≤ castZ (prod 1 d) := Int.ofNat_le.mpr (show e ≤ 1*d by rw [Nat.one_mul];exact small)
  exact ⟨z,⟨Int.le_trans x le,Int.le_trans y le⟩,seg⟩

theorem positive_law : PositiveLaw := by
  rintro d e c a b ⟨m,tr,many⟩
  exact (GentleTurn.lower_law d c a b ⟨m,relax tr,many⟩).1

private theorem named {d e : Nat} {c a b : Spot} (patt : Pattern d e c a b)
    (p : Spot) (hp : yes (inMask GentleTurn.chosen p)) :
    CoreHit d e c a p ∨ CoreHit d e c b p := by
  have h : p ∈ GentleTurn.chosen := of_decide_eq_true hp
  rcases List.mem_append.mp h with q|r
  · exact Or.inl (patt.1 p q)
  · right
    rcases List.mem_cons.mp r with eq|r
    · subst p;exact patt.2.1
    rcases List.mem_cons.mp r with eq|r
    · subst p;exact patt.2.2.1
    have eq := List.mem_singleton.mp r
    subst p;exact patt.2.2.2

theorem roster_law : RosterLaw := by
  rintro d e c a b m ⟨tr,many⟩ near
  have h := orientation_law _ _ _ _ _ ⟨m,tr,many⟩ near
  have joint : Track d e c a b (Joint m (inMask GentleTurn.chosen)) := by
    obtain ⟨pos,sm,ha,hb,ok⟩ := tr
    refine ⟨pos,sm,ha,hb,?_⟩
    intro p j
    rcases (Bool.or_eq_true _ _).mp j with left|right
    · exact ok _ left
    have good : CoreHit d e c a p ∨ CoreHit d e c b p :=
      h.elim (fun f => named f p right) (fun f => Or.symm (named f p right))
    rcases good with ⟨z,r,s⟩|⟨z,r,s⟩
    · exact ⟨z,r,Or.inl s⟩
    · exact ⟨z,r,Or.inr s⟩
  have cap := round_cap _ (OneBend.extension_law 1 _ ⟨d,c,a,b,relax joint⟩)
  have hitM : Inside report m (Joint m (inMask GentleTurn.chosen)) :=
    fun _ _ hp => Bool.or_eq_true_iff.mpr (Or.inl hp)
  have hitC : Inside report (inMask GentleTurn.chosen) (Joint m (inMask GentleTurn.chosen)) :=
    fun _ _ hp => Bool.or_eq_true_iff.mpr (Or.inr hp)
  have inc := reverse_inside _ _ _ hitM (Nat.le_trans cap many)
  have incC := reverse_inside _ _ _ hitC (Nat.le_trans cap (Nat.le_of_eq count_seven.symm))
  exact ⟨fun p h0 hp => incC p h0 (hitM p h0 hp),fun p h0 hp => inc p h0 (hitC p h0 hp)⟩

end SevenGate
