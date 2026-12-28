import CommonCell
noncomputable section
namespace SamePoint
open Lattice FineGrid CommonCell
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
    CommonCell.eval original (posX r) (posY r) = 0 := by
  have h := (positive_law _ lo hi).ne'
  norm_num [CommonCell.eval,original,conic,aa,bb,cc,dd,ee,ff,embed,posX,posY]
  field_simp
  unfold numerX numerY denom
  ring

def Compares (x u : K) :=
  ∀ n : Nat, n ≤ 6 → ∀ i : Int, (2*10^n*x ≤ i ↔ 2*10^n*u ≤ i) ∧
    (i ≤ 2*10^n*x ↔ i ≤ 2*10^n*u)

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

theorem compares_law (x u : K) (same : Same x u) : Compares x u := by
  intro n bound i
  have h : 0<2*(10:ℝ)^n := by positivity
  have e := threshold_law n bound i
  obtain ⟨a,b⟩ := same (i*10^(6-n))
  constructor
  · rw [←e,mul_le_mul_iff_right₀ h,mul_le_mul_iff_right₀ h];exact a
  · rw [←e,mul_le_mul_iff_right₀ h,mul_le_mul_iff_right₀ h];exact b

theorem reading_law (x u : K) (same : Compares x u) : SameReadings x u := by
  intro n bound i
  have a := (same n bound (2*i-1)).2
  have b := (same n bound (2*i+1)).1
  push_cast at a b
  exact and_congr a b

theorem shared_law (r : K) (lo : 0 ≤ r) (hi : r ≤ 1) :
    ∃ u v : K, CommonCell.eval rival u v=0 ∧
      Same (posX r) u ∧ Same (posY r) v ∧ Compares (posX r) u ∧ Compares (posY r) v := by
  obtain ⟨u,v,p,x,y⟩ := mimic_law _ _ (interior_law r lo hi) (parent_law r lo hi)
  exact ⟨u,v,p,x,y,compares_law _ _ x,compares_law _ _ y⟩

theorem combined_law (r : K) (lo : 0 ≤ r) (hi : r ≤ 1) :
    ∃ u v : K, CommonCell.eval rival u v=0 ∧
      ∀ m n : Nat, m ≤ 6 → n ≤ 6 → ∀ i j : Int,
        (Read m i (posX r) ∧ Read n j (posY r)) ↔ (Read m i u ∧ Read n j v) := by
  obtain ⟨u,v,p,_,_,x,y⟩ := shared_law r lo hi
  exact ⟨u,v,p,fun m n a b i j => and_congr (reading_law _ _ x m a i) (reading_law _ _ y n b j)⟩

theorem single_ellipse_law :
    0 < disc original ∧ det original ≠ 0 ∧ disc rival < 0 ∧ det rival ≠ 0 ∧
    ∀ r : K, 0 ≤ r → r ≤ 1 → ∃ u v : K, CommonCell.eval rival u v=0 ∧
        SameReadings (posX r) u ∧ SameReadings (posY r) v := by
  refine ⟨shapes_law.1,shapes_law.2.2.1,shapes_law.2.1,shapes_law.2.2.2,?_⟩
  intro r a b
  obtain ⟨u,v,p,_,_,x,y⟩ := shared_law r a b
  exact ⟨u,v,p,reading_law _ _ x,reading_law _ _ y⟩
end SamePoint
