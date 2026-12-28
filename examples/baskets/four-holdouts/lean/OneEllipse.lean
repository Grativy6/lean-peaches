import TwoDials
namespace OneEllipse
open Lean.Grind Std Guard Reports Precision TwoDials
attribute [local instance] Lean.Grind.Ring.intCast
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
abbrev X {K : Type} := @Guard.x K
abbrev Y {K : Type} := @Guard.y K
abbrev delta {K : Type} [CommRing K] := @Guard.deltaQ K _
abbrev sized {K : Type} [CommRing K] := @Guard.detQ K _
abbrev value {K : Type} [CommRing K] := @Guard.evalQ K _
abbrev move {K : Type} [CommRing K] := @Guard.diff K _
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

def shiftX (a b d : K) (p : XY K) :=
  (a+a)*X p + b*Y p + d

def shiftY (b c e : K) (p : XY K) :=
  (c+c)*Y p + b*X p + e

def full (a b c d e f : K) :=
  sized a b c d e + delta a b c*f

def through (a b c d e f : K) (p : XY K) :=
  value a b c d e p + f

def Hit (g i : Zed) (p : XY K) :=
  ∃ u v : Zed, reported g (trillion*longRawX i) (longDen i) u ∧
    reported g (trillion*longRawY i) (longDen i) v ∧
    InsideScaled g u (X p) ∧ InsideScaled g v (Y p)

def Allowed (s : Ticks) (g : Zed) (a b c d e f : K) :=
  ∀ i ∈ s, ∃ p : XY K, Hit g i p ∧ through a b c d e f p = 0

def Proper (a b c d e f : K) := 0 < delta a b c ∧ full a b c d e f ≠ 0

def Nonzero (a b c d e f : K) := ¬ (a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0)

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem hit_law (g j : Zed) (p : XY K) (h : Hit g (12*j) p) : Compatible g j p := by
  obtain ⟨u,v,ha,hb,hx,hy⟩ := h
  obtain ⟨xx,yy,zz⟩ := quarters_law j
  rw [xx,zz] at ha
  rw [yy,zz] at hb
  exact ⟨u,v,(cancel_law _ _ _ _).mp ha,(cancel_law _ _ _ _).mp hb,hx,hy⟩

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem shift_law (a b c d e f : K) (p q : XY K)
    (first : through a b c d e f p = 0) (other : through a b c d e f q = 0) :
    value a b c (shiftX a b d p) (shiftY b c e p) (move p q) = 0 := by
  have eq : value a b c (shiftX a b d p) (shiftY b c e p) (move p q) =
      through a b c d e f q - through a b c d e f p := by
    simp only [through, shiftX, shiftY, value, move, X, Y, evalQ, diff, dx, dy, pair, x, y]
    grind
  rw [eq,other,first];grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem translate_law (a b c d e f : K) (p : XY K) (onP : through a b c d e f p = 0) :
    sized a b c (shiftX a b d p) (shiftY b c e p) = full a b c d e f := by
  have ident : sized a b c (shiftX a b d p) (shiftY b c e p) =
      full a b c d e f - delta a b c * through a b c d e f p := by
    simp only [full, through, value, delta, sized, detQ, deltaQ, evalQ, shiftX, shiftY, X, Y]
    grind
  rw [ident,onP];grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem factors_law (a b c d e A B C D E : K)
    (h : A*b=a*B ∧ A*c=a*C ∧ A*d=a*D ∧ A*e=a*E) :
    A*A*delta a b c = a*a*delta A B C ∧
    A*A*A*sized a b c d e = a*a*a*sized A B C D E := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  constructor
  · have u : A*A*delta a b c = delta (A*a) (A*b) (A*c) := by unfold delta deltaQ;grind
    rw [u,h1,h2]
    unfold delta deltaQ;grind
  · have u : A*A*A*sized a b c d e = sized (A*a) (A*b) (A*c) (A*d) (A*e) := by unfold sized detQ;grind
    rw [u,h1,h2,h3,h4]
    unfold sized detQ;grind

private theorem times_ne {a b : K} (h : a≠0) (g : b≠0) : a*b≠0 := by
  by_cases ha : 0<a
  · by_cases hb : 0<b
    · have z := OrderedRing.mul_pos ha hb;grind
    have z := OrderedRing.mul_neg_of_pos_of_neg ha (show b<0 by grind);grind
  have na : a<0 := by grind
  by_cases hb : 0<b
  · have z := OrderedRing.mul_neg_of_pos_of_neg hb na
    rw [Lean.Grind.CommSemiring.mul_comm]
    grind
  have z := OrderedRing.mul_pos_of_neg_of_neg na (show b<0 by grind);grind

theorem transfer_law (a b c d e A B C D E : K)
    (nz : a ≠ 0) (hd : 0 < delta A B C) (ht : 0 < sized A B C D E)
    (h : A*b=a*B ∧ A*c=a*C ∧ A*d=a*D ∧ A*e=a*E) :
    0 < delta a b c ∧ sized a b c d e ≠ 0 := by
  obtain ⟨p,q⟩ := factors_law _ _ _ _ _ _ _ _ _ _ h
  have pp : 0 < a*a := by
    by_cases hx : 0<a
    · exact OrderedRing.mul_pos hx hx
    have z : a<0 := by grind
    exact OrderedRing.mul_pos_of_neg_of_neg z z
  constructor
  · have ok := OrderedRing.mul_pos pp hd
    rw [←p] at ok
    by_cases ha : A=0
    · rw [ha] at ok;grind
    have qq : 0<A*A := by
      by_cases hx : 0<A
      · exact OrderedRing.mul_pos hx hx
      have z : A<0 := by grind
      exact OrderedRing.mul_pos_of_neg_of_neg z z
    by_cases he : delta a b c = 0
    · rw [he] at ok;grind
    by_cases hn : delta a b c < 0
    · have bad := OrderedRing.mul_neg_of_pos_of_neg qq hn;grind
    grind
  · have k := times_ne (times_ne (times_ne nz nz) nz) (show sized A B C D E ≠ 0 by grind)
    intro z
    rw [z] at q
    rw [←q] at k;grind

theorem anchor_law (p q r s t : XY K) (a b c d e f : K)
    (c5 : Certified p q r s t) (nz : Nonzero a b c d e f)
    (hp : through a b c d e f p = 0) (hq : through a b c d e f q = 0)
    (hr : through a b c d e f r = 0) (hs : through a b c d e f s = 0)
    (ht : through a b c d e f t = 0) : Proper a b c d e f := by
  have fits := And.intro (shift_law _ _ _ _ _ _ _ _ hp hq) (And.intro
    (shift_law _ _ _ _ _ _ _ _ hp hr) (And.intro (shift_law _ _ _ _ _ _ _ _ hp hs) (shift_law _ _ _ _ _ _ _ _ hp ht)))
  have u := uniqueness_law _ _ _ _ _ _ _ _ _ _ c5 fits
  have ha : a≠0 := by
    intro z
    rw [z] at fits
    obtain ⟨b0,c0,d0,e0⟩ := kernel_law _ _ _ _ _ _ _ _ c5.2.1 fits
    apply nz
    simp only [through,value,evalQ] at hp
    unfold shiftX at d0
    unfold shiftY at e0
    grind
  unfold Proper
  rw [←translate_law _ _ _ _ _ _ _ hp]
  exact transfer_law _ _ _ _ _ _ _ _ _ _ ha c5.2.2.1 c5.2.2.2 u

theorem forces_law (s : Ticks) (hq : Anchors s) (k : Nat) (a b c d e f : K)
    (nz : Nonzero a b c d e f) (ok : Allowed s (tenPow k) a b c d e f) :
    Proper a b c d e f := by
  obtain ⟨i,j,l,m,n⟩ := hq
  obtain ⟨p,xp,hp⟩ := ok 0 i
  obtain ⟨q,xq,hq⟩ := ok 12 j
  obtain ⟨r,xr,hr⟩ := ok 24 l
  obtain ⟨u,xs,hs⟩ := ok 36 m
  obtain ⟨t,xt,ht⟩ := ok 48 n
  have f5 : Five (tenPow k) p q r u t :=
    ⟨hit_law _ 0 p xp,hit_law _ 1 q xq,hit_law _ 2 r xr,hit_law _ 3 u xs,hit_law _ 4 t xt⟩
  exact anchor_law p q r u t a b c d e f (twelve_law k _ _ _ _ _ f5) nz hp hq hr hs ht

def Threshold (K : Type) [CommRing K] [LE K] [LT K] (s : Ticks) (n : Nat) :=
  (n < 12 ∧ Duel s n) ∨
  (12 ≤ n ∧ ∃ k, n = 12+k ∧ tenPow n = trillion*tenPow k ∧
    ∀ a b c d e f : K, Nonzero a b c d e f → Allowed s (tenPow k) a b c d e f → Proper a b c d e f)

theorem precision_law (K : Type) [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] (s : Ticks) (p : Plan s) (n : Nat) :
    Threshold K s n := by
  by_cases hn : n<12
  · exact Or.inl ⟨hn,rivals_law s p n hn⟩
  · have e : n=12+(n-12) := by omega
    exact Or.inr ⟨by omega,n-12,e,by rw [← (decimal_law (n-12)).2, ← e],
      forces_law s (anchors_law s p) (n-12)⟩
end OneEllipse
