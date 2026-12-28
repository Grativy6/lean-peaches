import Fifth

namespace SameGaps
open SunflowerGaps OneBend

def Pixel : Nat → Nat → Spot → Spot → Spot → Spot → Prop :=
fun n d0 a b c p => Quad n (Stretch (castZ d0) a)
 (Stretch (castZ d0) b) (Stretch (castZ d0) c) (Stretch (castZ d0) p)

def Rate : Nat → Nat → Spot → Spot → Spot → Prop :=
fun n d0 a b p => leZ (mulZ (castZ d0) (Area a b p)) (mulZ (castZ n) (Length1 a b))

def Cheaper : Nat → Nat → Spot → Spot → Spot → Prop :=
fun n d0 a b p => ltZ (mulZ (castZ d0) (Area a b p)) (mulZ (castZ n) (Length1 a b))

def Slack : Nat → Nat → Spot → Spot → Spot → Spot → Prop :=
fun n d0 a b c p => someN (fun k => someN (fun q0 => both (positive q0)
  (both (ltZ (mulZ (castZ k) (castZ d0)) (mulZ (castZ n) (castZ q0))) (Pixel k q0 a b c p))))

def BoxLaw : Prop :=
allN (fun d0 => allP (fun a => allP (fun b => allP (fun p => eqZ (Area (Stretch (castZ d0) a) (Stretch (castZ d0) b) (Stretch (castZ d0) p))
 (mulZ (castZ d0) (mulZ (castZ d0) (Area a b p)))))))

def ScaleLaw : Prop :=
allN (fun d0 => allP (fun a => allP (fun b => eqZ (Length1 (Stretch (castZ d0) a) (Stretch (castZ d0) b))
 (mulZ (castZ d0) (Length1 a b)))))

def PriceLaw : Prop :=
allN (fun n => allN (fun d0 => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (positive d0) (imp (Strict a b c p)
  (iffP (Pixel n d0 a b c p)
    (either (Rate n d0 a b p) (either (Rate n d0 b c p) (Rate n d0 c a p)))))))))))

def MarginLaw : Prop :=
allN (fun n => allN (fun d0 => allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (positive d0) (imp (Strict a b c p)
  (iffP (Slack n d0 a b c p)
    (either (Cheaper n d0 a b p) (either (Cheaper n d0 b c p) (Cheaper n d0 c a p)))))))))))

theorem box_law : BoxLaw := by
  intro d a b p
  simp only [eqZ,Area,Stretch,pt,Xdiff,Ydiff,mulZ,castZ,xx,yy,subZ]
  grind

theorem scale_law : ScaleLaw := by
  intro d a b
  have e (x : Zed) : mag (d*x)=(d:Int)*mag x := by
    unfold mag
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natCast_mul]
  simp only [Length1,Norm,addZ,Xdiff,Ydiff,Stretch,pt,xx,yy,eqZ,mulZ,subZ,castZ]
  rw [←Int.mul_sub,←Int.mul_sub,e,e,Int.mul_add]

theorem resized {n d : Nat} {a b p : Spot} (hd : positive d) :
    Across n (Stretch d a) (Stretch d b) (Stretch d p) ↔ Rate n d a b p := by
  have u := SameGaps.box_law d a b p
  have v := SameGaps.scale_law d a b
  unfold eqZ mulZ castZ at u v
  unfold Across Rate leZ mulZ castZ
  rw [u,v,Int.mul_left_comm (n:Int)]
  have k : 0<(d:Int) := Int.ofNat_lt.mpr hd
  exact ⟨fun h => Int.le_of_mul_le_mul_left h k,fun h => Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt k)⟩

theorem price_law : PriceLaw := by
  intro n d a b c p hd h
  have pos (x y : Spot) (e : 0<Area x y p) : 0<Area (Stretch d x) (Stretch d y) (Stretch d p) := by
    have k : 0<(d:Int) := Int.ofNat_lt.mpr hd
    have v := SameGaps.box_law d x y p
    unfold eqZ castZ mulZ at v
    rw [v]
    exact Int.mul_pos k (Int.mul_pos k e)
  have s : Strict (Stretch d a) (Stretch d b) (Stretch d c) (Stretch d p) :=
    ⟨pos _ _ h.1,pos _ _ h.2.1,pos _ _ h.2.2⟩
  have go := SameGaps.threshold_law n _ _ _ _ s
  unfold iffP ExistsEdge either at go
  rw [resized hd,resized hd,resized hd] at go
  exact go

theorem span_pos {a b p : Spot} (h : 0<Area a b p) : 0<Length1 a b := by
  by_cases f : Xdiff a b=0 ∧ Ydiff a b=0
  · unfold Area subZ mulZ at h
    rw [f.1,f.2,Int.zero_mul,Int.zero_mul] at h
    grind
  unfold Length1 Norm addZ mag
  have z : (Xdiff a b).natAbs + (Ydiff a b).natAbs ≠ 0 := by
    intro t
    exact f ⟨Int.natAbs_eq_zero.mp (Nat.add_eq_zero_iff.mp t).1,
      Int.natAbs_eq_zero.mp (Nat.add_eq_zero_iff.mp t).2⟩
  rw [←Int.natCast_add]
  exact Int.ofNat_lt.mpr (Nat.pos_of_ne_zero z)

theorem below_price {n d k q : Nat} {a b p : Spot}
    (h : 0<Area a b p) (u : positive d) (v : positive q)
    (l : (k:Int)*d<(n:Int)*q) (f : Rate k q a b p) : Cheaper n d a b p := by
  have m : 0<(d:Int) := Int.ofNat_lt.mpr u
  have r : 0<(q:Int) := Int.ofNat_lt.mpr v
  unfold Rate leZ mulZ castZ at f
  have x := Int.mul_lt_mul_of_pos_right l (span_pos h)
  have y := Int.mul_le_mul_of_nonneg_left f (Int.le_of_lt m)
  have i : (q:Int)*((d:Int)*Area a b p)<q*((n:Int)*Length1 a b) := by
    rw [Int.mul_left_comm (q:Int) (d:Int),Int.mul_left_comm (q:Int) (n:Int)]
    rw [Int.mul_assoc,Int.mul_assoc,Int.mul_left_comm (k:Int)] at x
    exact Int.lt_of_le_of_lt y x
  exact Int.lt_of_mul_lt_mul_left i (Int.le_of_lt r)

theorem less {n d : Nat} {a b c p : Spot}
    (_hd : positive d) (s : Strict a b c p) (f : Cheaper n d a b p) :
    Slack n d a b c p := by
  have h : 0<Area a b p := s.1
  have i := span_pos h
  have e := Int.toNat_of_nonneg (Int.le_of_lt h)
  have g := Int.toNat_of_nonneg (Int.le_of_lt i)
  have pos : positive (Length1 a b).toNat := by unfold positive;grind
  refine ⟨(Area a b p).toNat,(Length1 a b).toNat,pos,?_,(price_law _ _ _ _ _ _ pos s).mpr (Or.inl ?_)⟩
  · unfold ltZ mulZ castZ
    rw [e,g,Int.mul_comm (Area a b p)]
    exact f
  · unfold Rate leZ mulZ castZ
    rw [e,g,Int.mul_comm]
    exact Int.le_refl _

theorem margin_law : MarginLaw := by
  rintro n d a b c p hd s
  constructor
  · rintro ⟨k,q,hq,l,fit⟩
    rcases (price_law _ _ _ _ _ _ hq s).mp fit with h|h|h
    · exact Or.inl (below_price s.1 hd hq l h)
    · exact Or.inr (Or.inl (below_price s.2.1 hd hq l h))
    · exact Or.inr (Or.inr (below_price s.2.2 hd hq l h))
  · rintro (f|f|f)
    · exact less hd s f
    · obtain ⟨k,q,h,u,l⟩ := less (a:=b) (b:=c) (c:=a) hd ⟨s.2.1,s.2.2,s.1⟩ f
      exact ⟨k,q,h,u,(rotate_law _ _ _ _ _).mpr l⟩
    · obtain ⟨k,q,h,u,l⟩ := less (a:=c) (b:=a) (c:=b) hd ⟨s.2.2,s.1,s.2.1⟩ f
      exact ⟨k,q,h,u,(rotate_law _ _ _ _ _).mp l⟩

end SameGaps
