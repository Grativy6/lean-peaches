import Shelter

namespace SameGaps
open SunflowerGaps OneBend

def Flat : Spot → Spot → Spot → Prop :=
fun a b p => eqZ (Area a b p) zz

def Far : Nat → Spot → Spot → Spot → Prop :=
fun w a b p => both (ltZ zz (Length1 a b))
  (both (leZ zz (Area a b p)) (leZ (Area a b p) (mulZ (castZ w) (Length1 a b))))

def BoxThree : Nat → Spot → Spot → Spot → Prop :=
fun w a b p => someN (fun d0 =>
 someP (fun x => someP (fun y => someP (fun z => both (positive d0)
   (both (Cell w d0 a x) (both (Cell w d0 b y) (both (Cell w d0 p z) (Flat x y z))))))))

def BetweenLaw : Prop :=
allP (fun a => allP (fun b => allP (fun c => imp (Flat a b c) (imp (inRange (xx a) (xx b) (xx c)) (imp (deny (eqZ (xx a) (xx b))) (Segment a b c))))))

def ThreeLaw : Prop :=
allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Flat a b c) (Arms a b c p)))))

def AlignedLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (BoxThree w a b c) (Quad w a b c p))))))

def CollinearLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Flat a b c) (Quad w a b c p))))))

def RepeatLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Quad w a b c p) (Quad w a b p c))))))

theorem move_dot (a b c : Spot) :
    OnLine (Ydiff a b) (negZ (Xdiff a b)) a c ↔ Area a b c=0 := by
  unfold OnLine Dot Area eqZ Ydiff Xdiff negZ addZ subZ mulZ
  grind

theorem keep_between (x y z a b c : Int)
    (ne : x≠y) (run : inRange x y z) (e : (y-x)*(c-a)=(z-x)*(b-a)) : inRange a b c := by
  unfold inRange at *
  have pos (i j k r s t : Int) (ij : i<j) (lo : i≤k) (hi : k≤j)
      (h : (j-i)*(t-r)=(k-i)*(s-r)) : r≤t ∧ t≤s ∨ s≤t ∧ t≤r := by
    have p : (j-i)*(s-t)=(j-k)*(s-r) := by grind
    rcases Int.le_total r s with f|f
    · have g := Int.mul_nonneg (show 0≤k-i by omega) (show 0≤s-r by omega)
      have u := Int.mul_nonneg (show 0≤j-k by omega) (show 0≤s-r by omega)
      have v : 0<j-i := by omega
      have a1 : 0≤t-r := Int.le_of_mul_le_mul_left (by rw [Int.mul_zero,h];exact g) v
      have a2 : 0≤s-t := Int.le_of_mul_le_mul_left (by rw [Int.mul_zero,p];exact u) v
      omega
    · have g := Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤k-i by omega) (show s-r≤0 by omega)
      have u := Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤j-k by omega) (show s-r≤0 by omega)
      have v : 0<j-i := by omega
      have a1 : t-r≤0 := Int.le_of_mul_le_mul_left (by rw [Int.mul_zero,h];exact g) v
      have a2 : s-t≤0 := Int.le_of_mul_le_mul_left (by rw [Int.mul_zero,p];exact u) v
      omega
  rcases run with ⟨l,r⟩|⟨l,r⟩
  · exact pos x y z a b c (by grind only) l r e
  · exact Or.symm (pos y x z b a c (by grind only) l r (by grind))

theorem between_law : BetweenLaw := by
  intro a b c h hx ne
  refine ⟨(move_dot _ _ _).mpr h,hx,keep_between _ _ _ _ _ _ ne hx ?_⟩
  unfold Flat eqZ Area zz Xdiff Ydiff mulZ subZ at h
  grind

theorem peg {a b : Spot} (ne : a≠b) : Arm a b := by
  intro h
  unfold eqZ Norm mag zz addZ Ydiff Xdiff subZ negZ at h
  rw [Int.natAbs_neg,← Int.natCast_add] at h
  have h0 := Int.ofNat_inj.mp (show ((yy b - yy a).natAbs + (xx b - xx a).natAbs : Nat) = (0:Int) from h)
  apply ne
  have x : xx b-xx a=0 := Int.natAbs_eq_zero.mp (Nat.add_eq_zero_iff.mp h0).2
  have y : yy b-yy a=0 := Int.natAbs_eq_zero.mp (Nat.add_eq_zero_iff.mp h0).1
  unfold xx at x
  unfold yy at y
  apply Prod.ext <;> grind only

theorem starts (a b : Spot) : Segment a b a := by
  unfold Segment OnLine both eqZ inRange
  grind

theorem ends (a b : Spot) : Segment a b b := by
  refine ⟨(move_dot _ _ _).mpr ?_,?_,?_⟩ <;>
    simp only [Area,Xdiff,Ydiff,subZ,mulZ,inRange] <;> grind

theorem join_two (a b : Spot) : ∃ z, Arm a z ∧ Segment a z a ∧ Segment a z b := by
  by_cases h : a=b
  · subst b
    exact ⟨pt (xx a+1) (yy a),peg (fun e => by
      have p := congrArg xx e
      simp [pt,xx] at p;grind only),starts _ _,starts _ _⟩
  exact ⟨b,peg h,starts _ _,ends _ _⟩

theorem mid {a b c : Spot} (h : Flat a b c)
    (x : inRange (xx a) (xx b) (xx c)) (p : xx a≠xx b ∨ inRange (yy a) (yy b) (yy c))
    (d : Spot) : Arms a b c d := by
  obtain ⟨s,hs,_,hd⟩ := join_two a d
  by_cases g : a=b
  · subst b
    obtain ⟨r,hr,ha,hc⟩ := join_two a c
    exact ⟨a,r,s,hr,hs,Or.inl ha,Or.inl ha,Or.inl hc,Or.inr hd⟩
  have t : Segment a b c := by
    rcases p with q|q
    · exact between_law _ _ _ h x q
    · exact ⟨(move_dot _ _ _).mpr h,x,q⟩
  exact ⟨a,b,s,peg g,hs,Or.inl (starts _ _),Or.inl (ends _ _),Or.inl t,Or.inr hd⟩

theorem rotate_arms {a b c p : Spot} (h : Arms a b c p) : Arms c a b p := by
  obtain ⟨o,r,s,f,g,l,m,n,k⟩ := h
  exact ⟨o,r,s,f,g,n,l,m,k⟩

theorem rotate_area (a b c : Spot) : Area a b c = Area b c a := by
  unfold Area Xdiff Ydiff mulZ subZ
  grind

theorem three_law : ThreeLaw := by
  intro a b c d h
  have f : Flat b c a := (rotate_area a b c).symm.trans h
  have g : Flat c a b := (rotate_area b c a).symm.trans f
  have median : (inRange (xx a) (xx b) (xx c) ∧ (xx a≠xx b ∨ inRange (yy a) (yy b) (yy c))) ∨
      (inRange (xx b) (xx c) (xx a) ∧ (xx b≠xx c ∨ inRange (yy b) (yy c) (yy a))) ∨
      (inRange (xx c) (xx a) (xx b) ∧ (xx c≠xx a ∨ inRange (yy c) (yy a) (yy b))) := by
    unfold inRange
    grind only
  rcases median with l|l|l
  · exact mid h l.1 l.2 d
  · exact rotate_arms (mid f l.1 l.2 d)
  · exact rotate_arms (rotate_arms (mid g l.1 l.2 d))

theorem aligned_law : AlignedLaw := by
  rintro w a b c p ⟨d,x,y,z,n,f,g,h,e⟩
  exact (capture_law _ _ _ _ _).mpr
    ⟨d,x,y,z,Stretch d p,n,f,g,h,in_cell _ _ _,three_law _ _ _ _ e⟩

theorem collinear_law : CollinearLaw := by
  intro w a b c p f
  exact center_law _ _ _ _ _ (three_law _ _ _ _ f)

theorem repeat_law : RepeatLaw := by
  intro w a b c p h
  have u := (cycle_law _ _ _ _ _).mp ((cycle_law _ _ _ _ _).mp h)
  have v := (swap_law _ _ _ _ _).mp u
  exact (cycle_law _ _ _ _ _).mp ((cycle_law _ _ _ _ _).mp v)

end SameGaps
