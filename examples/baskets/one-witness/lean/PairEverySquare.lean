import PairArcBox
noncomputable section
namespace PairEverySquare
open PairStrips PairWholeGrid PairArcBox
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def numerX (r : K) :=
  1117906717836720 + 938082390840*r + 220085019*r*r

def numerY (r : K) :=
  -114726784278288 + 652213807728*r - 119305347*r*r

def denom (r : K) :=
  1324473818080 - 620267928*r - 988036*r*r

def posX (r : K) :=
  numerX r/denom r

def posY (r : K) :=
  numerY r/denom r

def armX (r : K) :=
  640*1396 + 497*r

def armY (r : K) :=
  149*1396 - 497*r

def armZ (r : K) :=
  395*1396 + 497*r

def armH (r : K) :=
  439*1396 - 497*r

def leftLevel (r : K) :=
  308*armX r - 379*armY r

def rightLevel (r : K) :=
  874*armH r + 1078*armZ r

theorem expansion_law (r : K) :
    numerX r = armZ r*leftLevel r + armX r*rightLevel r ∧
    numerY r = armH r*leftLevel r - armY r*rightLevel r ∧
    denom r = 2*(armX r*armH r+armY r*armZ r) := by
  unfold numerX numerY denom leftLevel rightLevel armX armY armZ armH
  exact ⟨by ring,by ring,by ring⟩

theorem positive_law (r : K) (lo : 0 ≤ r) (hi : r ≤ 1) : 0<denom r := by
  unfold denom
  nlinarith [sq_nonneg r]

theorem interior_law (r : K) (lo : 0 ≤ r) (hi : r ≤ 1) : InRange (posX r) (posY r) := by
  have h := positive_law _ lo hi
  unfold InRange posX posY
  rw [le_div_iff₀ h, div_le_iff₀ h, ←mul_div_assoc, le_div_iff₀ h, div_le_iff₀ h]
  unfold numerX numerY denom
  have rr : r*r ≤ r := by nlinarith
  have z := mul_nonneg lo lo
  have end0 : 2*r-1 ≤ r*r := by nlinarith [sq_nonneg (r-1)]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem parent_law (r : K) (lo : 0 ≤ r) (hi : r ≤ 1) :
    PairArcBox.eval original (posX r) (posY r) = 0 := by
  have h := (positive_law _ lo hi).ne'
  norm_num [PairArcBox.eval,original,conic,aa,bb,cc,dd,ee,ff,embed,posX,posY]
  field_simp
  unfold numerX numerY denom
  ring

def Meets (c : Curve) (k i j : Int) := ∃ u v : K, Interior k i j u v ∧ PairArcBox.eval c u v=0

theorem digit_law (n : Nat) (bound : n ≤ 6) (i j : Int)
    (r : K) (lo : 0 ≤ r) (hi : r ≤ 1)
    (observed : InCell ((10:Int)^n) i j (posX r) (posY r)) :
    Meets rival ((10:Int)^n) i j := by
  have h : 1 ≤ (10:Int)^n := by
    have p : (0:Int)<10^n := by positivity
    omega
  exact mimic_law _ _ _ h (place_law n bound) _ _ (interior_law _ lo hi) (parent_law _ lo hi) observed

def AllReports (c : Curve) :=
  ∀ n : Nat, n ≤ 6 → ∀ i j : Int, ∀ r : K, 0 ≤ r → r ≤ 1 →
     InCell ((10:Int)^n) i j (posX r) (posY r) → Meets c ((10:Int)^n) i j

theorem one_rival_law :
    0 < disc original ∧ det original ≠ 0 ∧ disc rival < 0 ∧ det rival ≠ 0 ∧ AllReports rival :=
  ⟨shapes_law.1,shapes_law.2.2.1,shapes_law.2.1,shapes_law.2.2.2,digit_law⟩

theorem any_schedule_law {ι : Type} (n : ι → Nat) (x y : ι → Int) (r : ι → K)
    (times : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (cost : ∀ i, n i ≤ 6)
    (obs : ∀ i, InCell ((10:Int)^n i) (x i) (y i) (posX (r i)) (posY (r i))) :
    ∃ c : Curve, disc c < 0 ∧ det c ≠ 0 ∧
      ∀ i, Meets c ((10:Int)^n i) (x i) (y i) :=
  ⟨rival,shapes_law.2.1,shapes_law.2.2.2,
    fun i => digit_law _ (cost i) _ _ _ (times i).1 (times i).2 (obs i)⟩
end PairEverySquare
