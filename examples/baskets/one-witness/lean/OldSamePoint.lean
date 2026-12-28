import OldCommonCell
noncomputable section
namespace OldSamePoint
open OldLens OldLattice OldFineGrid OldCommonCell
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
    OldCommonCell.eval original (posX r) (posY r) = 0 := by
  have h := (positive_law _ lo hi).ne'
  norm_num [OldCommonCell.eval,original,conic,aa,bb,cc,dd,ee,ff,embed,posX,posY]
  field_simp
  unfold numerX numerY denom
  ring

def Read (n : Nat) (i : Int) (x : K) :=
  (2*i-1:ℝ) ≤ 2*10^n*x ∧ 2*10^n*x ≤ (2*i+1:ℝ)

def SameReadings (x u : K) := ∀ n : Nat, n ≤ 6 → ∀ i : Int, Read n i x ↔ Read n i u

theorem threshold_law (n : Nat) (bound : n ≤ 6) (i : Int) :
    2*(10:ℝ)^n * wall (i*10^(6-n)) = (i:ℝ) := by
  have e : (10:ℝ)^n * 10^(6-n) = 1000000 := by
    rw [←pow_add,show n+(6-n)=6 by omega]
    norm_num
  unfold wall embed
  push_cast
  calc
    _ = (10^n*10^(6-n))*(i:ℝ)/1000000 := by ring
    _ = _ := by rw [e];ring

theorem shared_law {view : Plan} (ok : Clean view) (r : K) (lo : 0 ≤ r) (hi : r ≤ 1) :
    ∃ u v : K, OldCommonCell.eval rival u v=0 ∧ Same view (posX r) u ∧ Same view (posY r) v :=
  mimic_law ok _ _ (interior_law r lo hi) (parent_law r lo hi)
end OldSamePoint
