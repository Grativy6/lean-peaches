import Limit

namespace LastDigit
open Lean.Grind Std Guard Sweep BandCases
attribute [local instance] Lean.Grind.Ring.intCast
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

def delta (a b c d e : XY K) :=
  deltaQ (lead a b c d e) (mix a b c d e) (tailQ a b c d e)
def testDelta (a b c d e : XY Zed) := delta a b c d e

def discZ (a b c d e : XY Zed) :=
  testDelta (shiftZ a) (shiftZ b) (shiftZ c) (shiftZ d) (shiftZ e)

def admissible (p q r s t u v w m n : XY Zed) :=
  bothI (visits p u) (bothI (visits q v) (bothI (visits r w)
    (bothI (visits s m) (visits t n))))

def Certain (K : Type) [CommRing K] [LE K] [LT K] (p q r s t u v w m n : XY Zed) :=
    ∀ a b c d e : XY K, low p u a → high q v b → low r w c → high s m d → low t n e →
       Certified (shift a) (shift b) (shift c) (shift d) (shift e)

def Elliptic (a b c d e : XY K) :=
    delta a b c d e < 0 ∧ 0 < fullDet a b c d e ∧
    conic a b c d e a=0 ∧ conic a b c d e b=0 ∧ conic a b c d e c=0 ∧
    conic a b c d e d=0 ∧ conic a b c d e e=0

def Rival (K : Type) [CommRing K] [LE K] [LT K] (p q r s t u v w m n : XY Zed) :=
    ∃ a b c d e : XY K, low p u a ∧ high q v b ∧ low r w c ∧ high s m d ∧ low t n e ∧
       Elliptic (shift a) (shift b) (shift c) (shift d) (shift e)

private theorem negative (i : Int) (h : i<0) : (i:K)<0 := by
  have g : (0:K) < ((0-i:Int):K) := OrderedRing.pos_intCast_of_pos _ (Int.sub_pos_of_lt h)
  rw [Ring.intCast_sub] at g;grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem cast_height (u v w m n : XY Zed) :
    lead (shift (image (K:=K) u)) (shift (image v)) (shift (image w)) (shift (image m)) (shift (image n))
      = (heightZ u v w m n:K) := by
  simp only [shift,shiftZ,image,heightZ,leadI,lead,firstW,secondW,turn,dx,dy,x,y,pairI,zx,zy,
      Ring.intCast_sub,Ring.intCast_mul,Ring.intCast_add,(show ((20:Int):K) = 20 by grind)]

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem cast_delta (u v w m n : XY Zed) :
    delta (shift (image (K:=K) u)) (shift (image v)) (shift (image w)) (shift (image m)) (shift (image n))
      = (discZ u v w m n:K) := by
  simp only [shift,shiftZ,image,discZ,testDelta,delta,deltaQ,mix,along,dk,tailQ,lead,firstW,secondW,turn,dx,dy,x,y,pairI,zx,zy,
      Ring.intCast_sub,Ring.intCast_mul,Ring.intCast_add,(show ((20:Int):K) = 20 by grind)]

theorem certain_law {p q r s t u v w m n : XY Zed} (ok : steady p q r s t)
    (insideCap : admissible p q r s t u v w m n) (win : heightZ u v w m n < 0) :
    Certain K p q r s t u v w m n := by
  obtain ⟨i,j,k,l,h⟩ := insideCap
  intro a b c d e ha hb hc hd he
  refine Sweep.signs_law _ _ _ _ _ (frame ok.1 ha.1 hb.1 hc.1 hd.1 he.1) ?_
  have q0 := cap ok i j k l h ha hb hc hd he
  rw [cast_height] at q0
  exact lt_of_le_of_lt q0 (negative _ win)

private theorem ellipse {a b c d e : XY K} (ht : Turns a b c d e) (h : delta a b c d e<0) :
    Elliptic a b c d e := by
  obtain ⟨i,j,k,l,f,g,p,q⟩ := ht
  refine ⟨h,?_,incidence_law _ _ _ _ _⟩
  rw [determinant_law]
  have u : 0 < firstW a b c d e := OrderedRing.mul_pos i j
  have v : 0 < secondW a b c d e := OrderedRing.mul_pos k l
  have z : 0 < firstW a b c d e + secondW a b c d e := by grind
  exact OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos (OrderedRing.mul_pos
    (OrderedRing.mul_pos (OrderedRing.mul_pos u v) f) g) p) q) z

theorem rival_law {p q r s t u v w m n : XY Zed} (ok : steady p q r s t)
    (insideCap : admissible p q r s t u v w m n) (loss : discZ u v w m n < 0) :
    Rival K p q r s t u v w m n := by
  obtain ⟨i,j,k,l,h⟩ := insideCap
  refine ⟨image u,image v,image w,image m,image n,
      ⟨at_site i,le_refl _,le_refl _⟩,⟨at_site j,le_refl _,le_refl _⟩,⟨at_site k,le_refl _,le_refl _⟩,
      ⟨at_site l,le_refl _,le_refl _⟩,⟨at_site h,le_refl _,le_refl _⟩,?_⟩
  apply ellipse (frame ok.1 (at_site i) (at_site j) (at_site k) (at_site l) (at_site h))
  rw [cast_delta]; exact negative _ loss

omit [OrderedRing K] in
theorem conflict_law {p q r s t u v w m n : XY Zed} (loss : Rival K p q r s t u v w m n) :
    ¬ Certain K p q r s t u v w m n := by
  obtain ⟨a,b,c,d,e,ha,hb,hc,hd,he,neg,_⟩ := loss
  intro h
  have pos := (h a b c d e ha hb hc hd he).2.2.1
  unfold delta at neg
  exact lt_irrefl (lt_trans neg pos)

end LastDigit
