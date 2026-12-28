import Frames

namespace SameGaps
open SunflowerGaps OneBend

def Unit : Zed → Zed :=
fun u => subZ (castZ (chooseN (smaller u zz) noneN two)) (castZ yesN)

def Nudge : Spot → Zed → Zed → Spot :=
fun p i j => pt (addZ (xx p) i) (addZ (yy p) j)

def Shadow : Nat → Zed → Zed → Spot → Spot :=
fun w u v p => Nudge p (negZ (mulZ (castZ w) (Unit u))) (negZ (mulZ (castZ w) (Unit v)))

def Strict : Spot → Spot → Spot → Spot → Prop :=
fun a b c z => both (ltZ zz (Area a b z))
  (both (ltZ zz (Area b c z)) (ltZ zz (Area c a z)))

def UnitLaw : Prop :=
allZ (fun u => both (eqZ (mulZ u (Unit u)) (mag u)) (either (eqZ (Unit u) (castZ yesN)) (eqZ (Unit u) (negZ (castZ yesN)))))

def ShadowLaw : Prop :=
allN (fun w => allZ (fun u => allZ (fun v => allP (fun p => allP (fun q => iffP (LowerEdge w u v p q) (leZ (Dot u v (Shadow w u v p)) (Dot u v q)))))))

def MoveLaw : Prop :=
allN (fun w => allZ (fun u => allZ (fun v => allP (fun a => allP (fun b => allP (fun p => imp (Lost w a b p) (ltZ zz (Area a b (Shadow w u v p)))))))))

def BalanceLaw : Prop :=
allP (fun a => allP (fun b => allP (fun c => allP (fun p => allZ (fun u => allZ (fun v => imp (Strict a b c p) (imp (leZ (Dot u v p) (Dot u v a))
 (imp (leZ (Dot u v p) (Dot u v b)) (imp (leZ (Dot u v p) (Dot u v c)) (deny (Proper u v)))))))))))

def NoLaw : Prop :=
allN (fun w => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Deep w a b c p) (deny (Quad w a b c p)))))))

theorem unit_law : UnitLaw := by
  intro u
  unfold Unit chooseN smaller eqZ both either subZ mulZ castZ yesN noneN two zz negZ mag
  split <;> simp_all <;> unfold Zed at * <;> omega

theorem shadow_law : ShadowLaw := by
  intro w u v p q
  have hx : u*Unit u=mag u := (unit_law u).1
  have hy : v*Unit v=mag v := (unit_law v).1
  have rule : Dot u v (Shadow w u v p)=Dot u v p-w*Norm u v := by
    unfold Shadow Nudge pt Dot Norm xx yy addZ mulZ negZ castZ
    simp only
    rw [←hx,←hy]
    grind
  change Dot u v p ≤ Dot u v q + w*Norm u v ↔ _
  rw [rule]
  unfold leZ
  grind

theorem project (w : Nat) (u r : Zed) :
    u*(-(w:Int)*Unit r) ≤ (w:Int)*mag u := by
  have n : u ≤ mag u := Int.le_natAbs
  have q : -u ≤ mag u := by unfold mag;unfold Zed at *;omega
  rcases (unit_law r).2 with h|h
  · change Unit r=1 at h
    rw [h,Int.mul_one,Int.mul_neg,Int.mul_comm u _,←Int.mul_neg]
    exact Int.mul_le_mul_of_nonneg_left q (by omega)
  · change Unit r= -1 at h
    rw [h,Int.mul_neg,Int.mul_one,Int.neg_neg,Int.mul_comm u _]
    exact Int.mul_le_mul_of_nonneg_left n (by omega)

theorem move_law : MoveLaw := by
  intro w u v a b p h
  have formula : Area a b (Shadow w u v p)=Area a b p+
      (Xdiff a b)*(-(w:Int)*Unit v)+(-Ydiff a b)*(-(w:Int)*Unit u) := by
    unfold Area Shadow Nudge pt Xdiff Ydiff xx yy addZ subZ mulZ negZ castZ
    simp only
    grind
  have lo := project w (-Xdiff a b) v
  have hi := project w (Ydiff a b) u
  rw [Int.neg_mul,show mag (-Xdiff a b)=mag (Xdiff a b) by simp [mag]] at lo
  rw [Int.neg_mul] at formula
  change (w:Int)*(mag (Xdiff a b)+mag (Ydiff a b))<Area a b p at h
  rw [Int.mul_add] at h
  change 0<Area a b (Shadow w u v p)
  grind only

theorem zero_sum {x y z i j k : Zed}
    (a : 0<x) (b : 0<y) (c : 0<z)
    (f : 0≤i) (g : 0≤j) (h : 0≤k)
    (s : x*i+y*j+z*k=0) : i=0 ∧ j=0 ∧ k=0 := by
  have t := Int.mul_nonneg (Int.le_of_lt a) f
  have u := Int.mul_nonneg (Int.le_of_lt b) g
  have v := Int.mul_nonneg (Int.le_of_lt c) h
  have one : ∀ r l : Int, 0<r → 0≤l → r*l=0 → l=0 := by
    intro r l hr _ e
    exact (Int.mul_eq_zero.mp e).resolve_left (Int.ne_of_gt hr)
  unfold Zed at *
  exact ⟨one _ _ a f (by omega),one _ _ b g (by omega),one _ _ c h (by omega)⟩

theorem sum_area (a b c p : Spot) :
    Area a b p+Area b c p+Area c a p=Area a b c := by
  unfold Area Xdiff Ydiff mulZ subZ
  grind

theorem regular {u v : Zed} {a b c : Spot} (e : Dot u v a=Dot u v b) (f : Dot u v a=Dot u v c)
    (n : Area a b c≠0) : u=0 ∧ v=0 := by
  have x : u*Area a b c=(Dot u v b-Dot u v a)*Ydiff a c-(Dot u v c-Dot u v a)*Ydiff a b := by
    unfold Dot Area Xdiff Ydiff mulZ subZ addZ
    grind
  have y : v*Area a b c=Xdiff a b*(Dot u v c-Dot u v a)-Xdiff a c*(Dot u v b-Dot u v a) := by
    unfold Dot Area Xdiff Ydiff mulZ subZ addZ
    grind
  rw [←e,←f] at x y
  simp only [Int.sub_self,Int.mul_zero,Int.zero_mul] at x y
  exact ⟨(Int.mul_eq_zero.mp x).resolve_right n,(Int.mul_eq_zero.mp y).resolve_right n⟩

theorem balance_law : BalanceLaw := by
  rintro a b c p u v ⟨s,t,r⟩ f g h proper
  have z : Area a b p*(Dot u v c-Dot u v p)+Area b c p*(Dot u v a-Dot u v p)+
      Area c a p*(Dot u v b-Dot u v p)=0 := by
    unfold Area Xdiff Ydiff Dot addZ subZ mulZ
    grind
  obtain ⟨x,y,z'⟩ := zero_sum s t r (Int.sub_nonneg_of_le h) (Int.sub_nonneg_of_le f) (Int.sub_nonneg_of_le g) z
  have n := sum_area a b c p
  unfold ltZ zz at s t r
  have e : Area a b c ≠0 := by grind only
  unfold leZ at f g h
  obtain ⟨q,j⟩ := regular (u:=u) (v:=v) (by grind only) (by grind only) e
  apply proper
  simp [Norm,eqZ,addZ,mag,zz,q,j]

theorem no_law : NoLaw := by
  rintro w a b c p ⟨x,y,z⟩ ⟨m,g,f⟩
  obtain ⟨i,j,k,l⟩ := (seeing_law _ _ _ _ _).mp f
  obtain ⟨u,v,ok,e⟩ := edge_law w m p g l
  exact balance_law a b c (Shadow w u v p) u v
    ⟨move_law _ _ _ _ _ _ x,move_law _ _ _ _ _ _ y,move_law _ _ _ _ _ _ z⟩
    ((shadow_law _ _ _ _ _).mp (e _ i)) ((shadow_law _ _ _ _ _).mp (e _ j))
    ((shadow_law _ _ _ _ _).mp (e _ k)) ok

end SameGaps
