import Crossings
noncomputable section
namespace OneDigit
open ClockAlgebra ClockRank Crossings
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192




def Match (k : K) (p q d : Q) := Legal d ∧ Shared k p d numX ∧ Shared k q d numY

def Recovers (k : K) := ∀ p q d : Q, Match k p q d →
    ∀ t : K, 0 ≤ t → t ≤ 1 → ratio p d t=ratio numX base t ∧ ratio q d t=ratio numY base t

theorem five_law (m : Int) (h : 1 ≤ m) (i : Int) (l : 0 ≤ i) (r : i ≤ 4) :
    ∃ t, Visit (10*Crossings.cast m) numX (8441*m+i) t := by
  have a : (1:K) ≤ m := by exact_mod_cast h
  have b : (0:K) ≤ i := by exact_mod_cast l
  have c : (i:K) ≤ 4 := by exact_mod_cast r
  apply visit_law
  all_goals norm_num [wave,ratio,numX,base,val,mkQ,qa,qb,qc,Crossings.cast]; linarith

theorem three_law (m : Int) (h : 1 ≤ m) (i : Int) (l : 0 ≤ i) (r : i ≤ 2) :
    ∃ t, Visit (10*Crossings.cast m) numY ((-866)*m+i) t := by
  have a : (1:K) ≤ m := by exact_mod_cast h
  have b : (0:K) ≤ i := by exact_mod_cast l
  have c : (i:K) ≤ 2 := by exact_mod_cast r
  apply visit_law
  all_goals norm_num [wave,ratio,numY,base,val,mkQ,qa,qb,qc,Crossings.cast]; linarith

theorem x_law (m : Int) (h : 1 ≤ m) (p d : Q) (leg : Legal d) (same : Shared (10*Crossings.cast m) p d numX) :
    Five (cross p numX d) := by
  have k : 0<10*Crossings.cast m := by
    have a : (1:K) ≤ m := by exact_mod_cast h
    unfold Crossings.cast;linarith
  obtain ⟨a,h0⟩ := five_law m h 0 (by decide) (by decide)
  obtain ⟨b,h1⟩ := five_law m h 1 (by decide) (by decide)
  obtain ⟨c,h2⟩ := five_law m h 2 (by decide) (by decide)
  obtain ⟨e,h3⟩ := five_law m h 3 (by decide) (by decide)
  obtain ⟨f,h4⟩ := five_law m h 4 (by decide) (by decide)
  have ord := ordered_law _ k _ progress_law.1
  have hit := forced_law _ k _ _ _ leg progress_law.1 same
  exact ⟨a,b,c,e,f,
    ord (8441*m+0) (8441*m+1) (by omega) _ _ h0 h1,
    ord (8441*m+1) (8441*m+2) (by omega) _ _ h1 h2,
    ord (8441*m+2) (8441*m+3) (by omega) _ _ h2 h3,
    ord (8441*m+3) (8441*m+4) (by omega) _ _ h3 h4,
    hit _ _ h0,hit _ _ h1,hit _ _ h2,hit _ _ h3,hit _ _ h4⟩

def ThreeOn (f : K → K) := ∃ a b c : K, a<b ∧ b<c ∧
  (val base a ≠ 0 ∧ f a=0) ∧ (val base b ≠ 0 ∧ f b=0) ∧ (val base c ≠ 0 ∧ f c=0)

theorem y_law (m : Int) (h : 1 ≤ m) (q d : Q) (leg : Legal d) (same : Shared (10*Crossings.cast m) q d numY) :
    ThreeOn (cross q numY d) := by
  have k : 0<10*Crossings.cast m := by
    have a : (1:K) ≤ m := by exact_mod_cast h
    unfold Crossings.cast;linarith
  obtain ⟨a,h0⟩ := three_law m h 0 (by decide) (by decide)
  obtain ⟨b,h1⟩ := three_law m h 1 (by decide) (by decide)
  obtain ⟨c,h2⟩ := three_law m h 2 (by decide) (by decide)
  have ord := ordered_law _ k _ progress_law.2
  have hit := forced_law _ k _ _ _ leg progress_law.2 same
  exact ⟨a,b,c,
    ord ((-866)*m+0) ((-866)*m+1) (by omega) _ _ h0 h1,
    ord ((-866)*m+1) ((-866)*m+2) (by omega) _ _ h1 h2,
    ⟨(base_law _ h0.1.le h0.2.1.le).ne',hit _ _ h0⟩,
    ⟨(base_law _ h1.1.le h1.2.1.le).ne',hit _ _ h1⟩,
    ⟨(base_law _ h2.1.le h2.2.1.le).ne',hit _ _ h2⟩⟩

theorem eight_law (p q d : Q) (hx : Five (cross p numX d))
    (hy : ThreeOn (cross q numY d)) :
    Identical p q d := by
  have den := (joint_law _ _ hx).2
  have lower (t : K) (k : val base t ≠ 0 ∧ cross q numY d t=0) : qa base*val q t - qa d*val numY t=0 := by
    obtain ⟨z,k⟩ := k
    have v := den t
    unfold cross at k
    apply mul_left_cancel₀ z
    calc
      _ = qa base*(val q t*val base t-val numY t*val d t)+val numY t*(qa base*val d t-qa d*val base t) := by ring
      _ = _ := by rw [k,v];ring
  obtain ⟨a,b,c,u,v,g1,g2,g3⟩ := hy
  exact recover_law p q d hx ⟨a,b,c,u,v,lower _ g1,lower _ g2,lower _ g3⟩

theorem clock_law (m : Int) (h : 1 ≤ m) (p q d : Q) (ok : Match (10*Crossings.cast m) p q d) :
    Identical p q d :=
  eight_law _ _ _ (x_law m h p d ok.1 ok.2.1) (y_law m h q d ok.1 ok.2.2)

theorem sufficient_law (n : Nat) : Recovers (10^(n+1)) := by
  have h : 1 ≤ (10:Int)^n := by
    have z : (0:Int)<10^n := by positivity
    omega
  intro p q d ok
  have k : (10:K)^(n+1) = 10*Crossings.cast ((10:Int)^n) := by unfold Crossings.cast;push_cast;ring
  rw [k] at ok
  exact motion_law _ _ _ ok.1 (clock_law _ h _ _ _ ok)
end OneDigit
