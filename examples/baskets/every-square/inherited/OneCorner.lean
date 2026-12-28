import DialSets
namespace OneCorner
open Lean.Grind Std Guard Reports DialSets
attribute [local instance] Lean.Grind.Ring.intCast
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

def cell (n u d a b : Zed) :=
  bothI (strictRound (n*u) d (nearest (n*u) d))
   (bothI (strictRound (n*a) trillion (nearest (n*u) d))
          (strictRound (n*b) trillion (nearest (n*u) d)))

def attests (n : Zed) (s : Stamp) (k : Zed) :=
  bothI (cell n (arcRawX (moment s)) (arcDen (moment s)) (zx (center s)) (zx (offsetBy s k)))
        (cell n (arcRawY (moment s)) (arcDen (moment s)) (zy (center s)) (zy (offsetBy s k)))

def sameCells (n : Zed) (p q r s t : Stamp) :=
  bothI (attests n p 3) (bothI (attests n q (-3)) (bothI (attests n r 3)
    (bothI (attests n s (-3)) (attests n t 3))))

private theorem both {a b : Bool} (h : andB a b = true) : a=true ∧ b=true := by
  cases a <;> cases b <;> simp [andB] at *

private theorem strict_of {a b c : Zed} (h : strictB a b c = true) : strictRound a b c :=
  (show 2*absI (a-c*b)<b from _root_.of_decide_eq_true h)

private theorem cell_of {n u d x y : Zed} (h : shareB n u d x y = true) : cell n u d x y :=
  ⟨strict_of (both h).1, strict_of (both (both h).2).1,strict_of (both (both h).2).2⟩

private theorem pair_of {n : Zed} {p : Stamp} {k : Zed} (h : pairB n p k = true) : attests n p k :=
  ⟨cell_of (both h).1,cell_of (both h).2⟩

theorem cells_law (n : Zed) (p q r s t : Stamp) (h : coexist n p q r s t = true) :
    sameCells n p q r s t := by
  simp only [coexist,andB,Bool.and_eq_true] at h
  obtain ⟨a,b,c,d,e⟩ := h
  exact ⟨pair_of a,pair_of b,pair_of c,pair_of d,pair_of e⟩

def Plan (d : Nat) (p q r s t : Stamp) :=
  d < 12 ∧ table (tenPow d) p q r s t ∧ covers p q r s t ∧ opposing p q r s t ∧
  ∀ n : Nat, n<12 → n≠d → coexist (tenPow n) p q r s t = true

theorem seven_law : Plan 7 s70 s71 s72 s73 s74 := by
  refine ⟨by decide,seven_table,seven_corner,seven_rivals,?_⟩
  have h := seven_shared
  simp only [sevenB,andB,Bool.and_eq_true] at h
  obtain ⟨a,b,c,d,e,f,g,h0,i,j,k⟩ := h
  intro t u v
  by_cases p0 : t=0
  · subst t;exact a
  by_cases p1 : t=1
  · subst t;exact b
  by_cases p2 : t=2
  · subst t;exact c
  by_cases p3 : t=3
  · subst t;exact d
  by_cases p4 : t=4
  · subst t;exact e
  by_cases p5 : t=5
  · subst t;exact f
  by_cases p6 : t=6
  · subst t;exact g
  by_cases p8 : t=8
  · subst t;exact h0
  by_cases p9 : t=9
  · subst t;exact i
  by_cases p10 : t=10
  · subst t;exact j
  by_cases p11 : t=11
  · subst t;exact k
  omega

theorem eight_law : Plan 8 s80 s81 s82 s83 s84 := by
  refine ⟨by decide,eight_table,eight_corner,eight_rivals,?_⟩
  have h := eight_shared
  simp only [eightB,andB,Bool.and_eq_true] at h
  obtain ⟨a,b,c,d,e,f,g,h0,i,j,k⟩ := h
  intro t u v
  by_cases p0 : t=0
  · subst t;exact a
  by_cases p1 : t=1
  · subst t;exact b
  by_cases p2 : t=2
  · subst t;exact c
  by_cases p3 : t=3
  · subst t;exact d
  by_cases p4 : t=4
  · subst t;exact e
  by_cases p5 : t=5
  · subst t;exact f
  by_cases p6 : t=6
  · subst t;exact g
  by_cases p7 : t=7
  · subst t;exact h0
  by_cases p9 : t=9
  · subst t;exact i
  by_cases p10 : t=10
  · subst t;exact j
  by_cases p11 : t=11
  · subst t;exact k
  omega

theorem nine_law : Plan 9 s90 s91 s92 s93 s94 := by
  refine ⟨by decide,nine_table,nine_corner,nine_rivals,?_⟩
  have h := nine_shared
  simp only [nineB,andB,Bool.and_eq_true] at h
  obtain ⟨a,b,c,d,e,f,g,h0,i,j,k⟩ := h
  intro t u v
  by_cases p0 : t=0
  · subst t;exact a
  by_cases p1 : t=1
  · subst t;exact b
  by_cases p2 : t=2
  · subst t;exact c
  by_cases p3 : t=3
  · subst t;exact d
  by_cases p4 : t=4
  · subst t;exact e
  by_cases p5 : t=5
  · subst t;exact f
  by_cases p6 : t=6
  · subst t;exact g
  by_cases p7 : t=7
  · subst t;exact h0
  by_cases p8 : t=8
  · subst t;exact i
  by_cases p10 : t=10
  · subst t;exact j
  by_cases p11 : t=11
  · subst t;exact k
  omega

def Taken (s : Stamp) (d : Zed) (p : XY K) :=
  ∃ a b : Zed, reported 1 (d*arcRawX (moment s)) (arcDen (moment s)) a ∧
    reported 1 (d*arcRawY (moment s)) (arcDen (moment s)) b ∧ inside (2*a,2*b) p

def Later (s : Stamp) (g : Zed) (p : XY K) :=
  ∃ a b : Zed, reported g (trillion*arcRawX (moment s)) (arcDen (moment s)) a ∧
    reported g (trillion*arcRawY (moment s)) (arcDen (moment s)) b ∧
    InsideScaled g a (x p) ∧ InsideScaled g b (y p)

theorem integer_law (n d c a : Int) (h : strictRound n d c) (g : reported 1 n d a) : a=c := by
  unfold strictRound strictI at h
  unfold reported weakI at g
  change 2*((n-c*d).natAbs:Int)<d at h
  change 2*((1*n-a*d).natAbs:Int)≤d at g
  have hd : 0<d := by omega
  have left : -d < 2*(n-c*d) ∧ 2*(n-c*d)<d := by omega
  have right : -d ≤ 2*(n-a*d) ∧ 2*(n-a*d)≤d := by omega
  by_cases b : a<c
  · have r := Int.mul_le_mul_of_nonneg_right (show a+1≤c by omega) (Int.le_of_lt hd)
    grind
  by_cases b : c<a
  · have r := Int.mul_le_mul_of_nonneg_right (show c+1≤a by omega) (Int.le_of_lt hd)
    grind
  omega

omit [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem target_law (s : Stamp) (d : Zed) (p : XY K) (cal : sound d s) :
    Taken s d p ↔ inside (dbl s) p := by
  constructor
  · rintro ⟨a,b,ha,hb,v⟩
    rw [integer_law _ _ _ _ cal.1.1 ha, integer_law _ _ _ _ cal.1.2 hb] at v
    exact v
  · intro h
    refine ⟨zx (coarse s),zy (coarse s),?_,?_,h⟩
    · unfold reported weakI; rw [Int.one_mul];exact Int.le_of_lt cal.1.1
    · unfold reported weakI; rw [Int.one_mul];exact Int.le_of_lt cal.1.2

theorem later_law (s : Stamp) (d g : Zed) (p : XY K)
    (cal : sound d s) (pos : 1≤g) (h : Later s g p) : inside (fine s) p := by
  obtain ⟨a,b,ha,hb,v,w⟩ := h
  obtain ⟨v1,v2⟩ := band_law _ _ _ _ _ cal.2.1 ha pos
  obtain ⟨w1,w2⟩ := band_law _ _ _ _ _ cal.2.2 hb pos
  exact ⟨scale_band _ _ _ _ pos v1 v2 v,scale_band _ _ _ _ pos w1 w2 w⟩

theorem at_peak_law {m : Nat} {p q r s t : Stamp} (plan : Plan m p q r s t)
    (a b c d e : XY K) (ha : Taken p (tenPow m) a) (hb : Taken q (tenPow m) b)
    (hc : Taken r (tenPow m) c) (hd : Taken s (tenPow m) d) (he : Taken t (tenPow m) e) :
    Certified a b c d e := by
  obtain ⟨_,⟨_,p1,p2,p3,p4,p5⟩,⟨pass,_⟩,_⟩ := plan
  exact BandCases.box_law pass ((target_law _ _ _ p1).mp ha) ((target_law _ _ _ p2).mp hb)
    ((target_law _ _ _ p3).mp hc) ((target_law _ _ _ p4).mp hd) ((target_law _ _ _ p5).mp he)

theorem tail_law {m : Nat} {p q r s t : Stamp} (plan : Plan m p q r s t) (k : Nat)
    (a b c d e : XY K) (ha : Later p (tenPow k) a) (hb : Later q (tenPow k) b)
    (hc : Later r (tenPow k) c) (hd : Later s (tenPow k) d) (he : Later t (tenPow k) e) :
    Certified a b c d e := by
  obtain ⟨_,⟨_,p1,p2,p3,p4,p5⟩,⟨_,pass⟩,_⟩ := plan
  have z := (decimal_law k).1
  exact BandCases.box_law pass (later_law _ _ _ _ p1 z ha) (later_law _ _ _ _ p2 z hb)
    (later_law _ _ _ _ p3 z hc) (later_law _ _ _ _ p4 z hd) (later_law _ _ _ _ p5 z he)

def Result (K : Type) [CommRing K] [LE K] [LT K] (m : Nat) (p q r s t : Stamp) (n : Nat) :=
  (n=m ∧ ∀ a b c d e : XY K, Taken p (tenPow n) a → Taken q (tenPow n) b →
    Taken r (tenPow n) c → Taken s (tenPow n) d → Taken t (tenPow n) e → Certified a b c d e) ∨
  (n<12 ∧ n≠m ∧ opposing p q r s t ∧ sameCells (tenPow n) p q r s t) ∨
  (12≤n ∧ ∃ k, n=12+k ∧ tenPow n = trillion*tenPow k ∧ ∀ a b c d e : XY K,
    Later p (tenPow k) a → Later q (tenPow k) b → Later r (tenPow k) c →
    Later s (tenPow k) d → Later t (tenPow k) e → Certified a b c d e)

theorem precision_law (K : Type) [CommRing K] [LE K] [LT K] [IsLinearOrder K]
    [LawfulOrderLT K] [OrderedRing K] {m : Nat} {p q r s t : Stamp}
    (h : Plan m p q r s t) (n : Nat) : Result K m p q r s t n := by
  by_cases eq : n=m
  · subst n;exact Or.inl ⟨rfl,at_peak_law h⟩
  by_cases lo : n<12
  · exact Or.inr (Or.inl ⟨lo,eq,h.2.2.2.1,cells_law _ _ _ _ _ _ (h.2.2.2.2 n lo eq)⟩)
  have u : n=12+(n-12) := by omega
  exact Or.inr (Or.inr ⟨by omega,n-12,u,by rw [←(decimal_law (n-12)).2,←u],tail_law h (n-12)⟩)
end OneCorner
