import PairEverySquare
noncomputable section
namespace PairOverlap
open PairStrips PairArcBox PairEverySquare
set_option maxHeartbeats 5800000
set_option maxRecDepth 8000

def Coarse (x y : K) := InCell 100000 84469454 (-8635214) x y
def Fine (x y : K) := InCell 1000000 844694545 (-86352135) x y
def Twin (t : K) := Coarse (posX t) (posY t) ∧ Fine (posX t) (posY t)
def now : K := 59419113615 / 100000000000
def edgeX : K := 1689389090 / 2000000
def edgeY : K := -172704271 / 2000000

theorem exact_prints : 0 < now ∧ now < 1 ∧ Twin now := by
  norm_num [Twin,Coarse,Fine,InCell,now,posX,posY,numerX,numerY,denom]

theorem signed_law : 0 < PairArcBox.eval original edgeX edgeY ∧ PairArcBox.eval rival edgeX edgeY < 0 := by
  norm_num [PairArcBox.eval,original,rival,conic,aa,bb,cc,dd,ee,ff,embed,edgeX,edgeY]

theorem exclusion_law (x y : K) (h : Coarse x y) (g : Fine x y) :
    PairArcBox.eval rival x y < 0 := by
  norm_num [Coarse,Fine,InCell] at h g
  have xx : x ≤ edgeX := by unfold edgeX;linarith
  have yy : edgeY ≤ y := by unfold edgeY;linarith
  have u := mul_nonneg (sub_nonneg.mpr xx)
    (show 0 ≤ embed (aa rival)*(x+edgeX) + embed (bb rival)*edgeY + embed (dd rival) by
      norm_num [rival,conic,embed,aa,bb,dd,edgeX,edgeY];linarith)
  have v := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr yy)
    (show 0 ≤ -(embed (cc rival)*(edgeY+y) + embed (bb rival)*x + embed (ee rival)) by
      norm_num [rival,conic,embed,cc,bb,ee,edgeY];linarith)
  have neg := signed_law.2
  unfold PairArcBox.eval at neg ⊢
  linarith only [neg,u,v]

theorem two_visits_law :
    Meets rival 100000 84469454 (-8635214) ∧ Meets rival 1000000 844694545 (-86352135) ∧
    ¬ ∃ x y, Coarse x y ∧ Fine x y ∧ PairArcBox.eval rival x y = 0 := by
  obtain ⟨a,b,h,g⟩ := exact_prints
  refine ⟨?_,?_,?_⟩
  · exact digit_law 5 (by decide) _ _ now a.le b.le h
  · exact digit_law 6 (by decide) _ _ now a.le b.le g
  · rintro ⟨x,y,c,d,e⟩
    exact (ne_of_lt (exclusion_law x y c d)) e

theorem time_band (t : K) (lo : 0 ≤ t) (hi : t ≤ 1) (h : Twin t) :
    59419113614 < 100000000000*t ∧ 100000000000*t < 59419113616 := by
  have d := positive_law t lo hi
  unfold Twin Coarse Fine InCell posX posY at h
  norm_num at h
  have m := h.1.2.1
  have n := h.2.2.2.1
  rw [←mul_div_assoc,div_le_iff₀ d] at m
  rw [←mul_div_assoc,le_div_iff₀ d] at n
  unfold numerX denom at m
  unfold numerY denom at n
  constructor
  · nlinarith only [n, sq_nonneg (100000000000*t-59419113614)]
  · nlinarith only [m, sq_nonneg (100000000000*t-59419113616)]

theorem tick_law (j : Int) (lo : 0 ≤ j) (hi : j ≤ 100000000000) :
    Twin ((j:ℝ)/100000000000) ↔ j=59419113615 := by
  constructor
  · intro h
    have a : (0:ℝ) ≤ j := by exact_mod_cast lo
    have b : (j:ℝ) ≤ 100000000000 := by exact_mod_cast hi
    obtain ⟨p,q⟩ := time_band _ (by linarith) (by linarith) h
    have x : (59419113614:ℝ)<j := by linarith
    have y : (j:ℝ)<59419113616 := by linarith
    have i : 59419113614<j := by exact_mod_cast x
    have k : j<59419113616 := by exact_mod_cast y
    omega
  · rintro rfl
    push_cast;exact exact_prints.2.2

theorem earlier_ticks (j : Int) (lo : 0 ≤ j) (hi : j ≤ 10000000000) :
    ¬Twin ((j:ℝ)/10000000000) := by
  intro h
  have w : ((10*j:Int):ℝ)/100000000000=(j:ℝ)/10000000000 := by push_cast;ring
  rw [←w] at h
  have g := (tick_law (10*j) (by omega) (by omega)).mp h
  omega
end PairOverlap
