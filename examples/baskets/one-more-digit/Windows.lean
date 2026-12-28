import Decisions

namespace LastDigit
open Lean.Grind Std Guard Sweep BandCases
attribute [local instance] Lean.Grind.Ring.intCast
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
variable {K : Type} [CommRing K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

def upWall (k u n : Zed) :=
  bothI (sideI 0 k) (bothI (sideI (u-k) n) (sideI n (u+k+1)))

def downWall (k u n : Zed) :=
  bothI (sideI 0 k) (bothI (sideI (u-k-1) n) (sideI n (u+k)))

def oldBand (k u : Zed) :=
  iv (u-k) (u+k)

def denominator (j : Zed) :=
  1324473818080 * 10000000000000 * 10000000000000 - 620267928 * 10000000000000 * j - 988036 * j * j

def xFromTime (j : Zed) :=
  1117906717836720 * 10000000000000 * 10000000000000 + 938082390840 * 10000000000000 * j + 220085019 * j * j

def yFromTime (j : Zed) :=
  (0-114726784278288) * 10000000000000 * 10000000000000 + 652213807728 * 10000000000000 * j - 119305347 * j * j

def roundedB (j scale nt tick : Zed) :=
  joinB (belowZ ((tick-1) * denominator j) (2 * scale * nt)) (belowZ (2 * scale * nt) ((tick+1) * denominator j))

def scaleB (j scale : Zed) (u : XY Zed) :=
  joinB (roundedB j scale (xFromTime j) (zx u)) (roundedB j scale (yFromTime j) (zy u))

def legalB (k t : Zed) :=
  joinB (belowZ (0-k) t) (atleastZ t k)

def wallsB (k signX : Zed) (o f : XY Zed) :=
  joinB (legalB k (signX * (zx f - k * zx o))) (legalB k ((0-signX) * (zy f - k * zy o)))

def testedB (j scale k s : Zed) (o f : XY Zed) :=
  joinB (belowZ 0 (denominator j)) (joinB (scaleB j scale o) (joinB (scaleB j (scale*k) f) (wallsB k s o f)))

def calB (scale k a b c d e : Zed) (o f : Deck) :=
  joinB (testedB a scale k 1 (pick0 o) (pick0 f))
   (joinB (testedB b scale k (-1) (pick1 o) (pick1 f))
    (joinB (testedB c scale k 1 (pick2 o) (pick2 f))
     (joinB (testedB d scale k (-1) (pick3 o) (pick3 f))
             (testedB e scale k 1 (pick4 o) (pick4 f)))))

private theorem ord (a b : Int) (h : a≤b) : (a:K)≤(b:K) := by
  have g := OrderedRing.nonneg_intCast_of_nonneg (R:=K) _ (Int.sub_nonneg_of_le h)
  rw [Ring.intCast_sub] at g;grind

theorem upper_law {k u n : Zed} {r : K} (s : upWall k u n) (h : inBand (unitBox n) r) :
    inBand (oldBand k u) r ↔ (n=u+k → r ≤ (n:K)) := by
  obtain ⟨k0,a,b⟩ := s
  unfold sideI at k0 a b
  change ((n-1:Int):K) ≤ r ∧ r ≤ ((n+1:Int):K) at h
  change (((u-k:Int):K) ≤ r ∧ r ≤ ((u+k:Int):K)) ↔ _
  constructor
  · intro t hp; rw [hp];exact t.2
  · intro g
    refine ⟨le_trans (ord _ _ (by grind)) h.1,?_⟩
    by_cases hp : n=u+k
    · rw [←hp]; exact g hp
    · exact le_trans h.2 (ord _ _ (by grind))

theorem lower_law {k u n : Zed} {r : K} (s : downWall k u n) (h : inBand (unitBox n) r) :
    inBand (oldBand k u) r ↔ (n=u-k → (n:K) ≤ r) := by
  obtain ⟨k0,a,b⟩ := s
  unfold sideI at k0 a b
  change ((n-1:Int):K) ≤ r ∧ r ≤ ((n+1:Int):K) at h
  change (((u-k:Int):K) ≤ r ∧ r ≤ ((u+k:Int):K)) ↔ _
  constructor
  · intro t hp; rw [hp];exact t.1
  · intro g
    refine ⟨?_,le_trans h.2 (ord _ _ (by grind))⟩
    by_cases hp : n=u-k
    · rw [←hp];exact g hp
    · exact le_trans (ord _ _ (by grind)) h.1

theorem align_law (k o n : Zed) (hk : 0<k) :
    (legalB k (1 * (n-k*o)) = true ↔ upWall k (k*o) n) ∧
    (legalB k ((-1) * (n-k*o)) = true ↔ downWall k (k*o) n) := by
  simp only [legalB,joinB,belowZ,atleastZ,Bool.and_eq_true,decide_eq_true_eq,upWall,downWall,bothI,sideI]
  grind

end LastDigit
