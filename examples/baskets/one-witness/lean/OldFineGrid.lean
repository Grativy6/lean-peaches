import OldFence
import OldGridOrder
namespace OldFineGrid
open OldLattice OldGridOrder OldFence
set_option maxHeartbeats 6800000
set_option maxRecDepth 16000

def scale : Int := 2000000
def Conflict (u v : Int) :=
    (u = 1688103492 ∧ v = (-173230345)) ∨
    (u = 1688120942 ∧ v = (-173223200)) ∨
    (u = 1688163849 ∧ v = (-173205632)) ∨
    (u = 1688170209 ∧ v = (-173203028)) ∨
    (u = 1688179031 ∧ v = (-173199416)) ∨
    (u = 1689405784 ∧ v = (-172697444)) ∨
    (u = 1690054737 ∧ v = (-172432140))

def SafeSides (i v : Int) :=
  838*scale ≤ i-1 ∧ i+1 ≤ 852*scale ∧
  value original (i-1) v scale < 0 ∧ value rival (i-1) v scale < 0 ∧
  0 < value original (i+1) v scale ∧ 0 < value rival (i+1) v scale

theorem switch_law (u v : Int) (p : Conflict u v) :
    0 < value original u v scale ∧ value rival u v scale < 0 ∧
    1688076732 < u ∧ u ≤ 1690286444 ∧ -173241302 < v ∧ v ≤ -172337454 := by
  rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

theorem bypass (u i v : Int) (g : onGrid scale u v) (miss : u ≠ i) (s : SafeSides i v) :
    aligned scale u v := by
  obtain ⟨l,h,a,b⟩ := g
  obtain ⟨l0,h0,e,f,w,k⟩ := s
  have pos : 0 < scale := by decide
  by_cases lo : u < i
  · exact .inl ⟨Int.lt_of_le_of_lt (order_law original (.inl rfl) u (i-1) v scale l (by omega) (by omega) a b pos) e,
      Int.lt_of_le_of_lt (order_law rival (.inr rfl) u (i-1) v scale l (by omega) (by omega) a b pos) f⟩
  · exact .inr ⟨Int.lt_of_lt_of_le w (order_law original (.inl rfl) (i+1) u v scale (by omega) (by omega) h a b pos),
      Int.lt_of_lt_of_le k (order_law rival (.inr rfl) (i+1) u v scale (by omega) (by omega) h a b pos)⟩

theorem aligned_law (u v : Int) (row : -173241304 ≤ v ∧ v ≤ -172337450)
    (scope : onGrid scale u v) (free : ¬Conflict u v) : aligned scale u v := by
  unfold scale at *
  by_cases h0 : v ≤ -173230346
  · exact tree_law _ _ _ _ _ (by decide) (by omega) (by omega) scope range0 pass0_law
  by_cases e0 : v = -173230345
  · subst v; by_cases k : u = 1688103492
    · exfalso;apply free;unfold Conflict;omega
    · exact bypass u 1688103492 (-173230345) scope k (by unfold SafeSides;decide +kernel)
  by_cases h1 : v ≤ -173223201
  · exact tree_law _ _ _ _ _ (by decide) (by omega) (by omega) scope range1 pass1_law
  by_cases e1 : v = -173223200
  · subst v; by_cases k : u = 1688120942
    · exfalso;apply free;unfold Conflict;omega
    · exact bypass u 1688120942 (-173223200) scope k (by unfold SafeSides;decide +kernel)
  by_cases h2 : v ≤ -173205633
  · exact tree_law _ _ _ _ _ (by decide) (by omega) (by omega) scope range2 pass2_law
  by_cases e2 : v = -173205632
  · subst v; by_cases k : u = 1688163849
    · exfalso;apply free;unfold Conflict;omega
    · exact bypass u 1688163849 (-173205632) scope k (by unfold SafeSides;decide +kernel)
  by_cases h3 : v ≤ -173203029
  · exact tree_law _ _ _ _ _ (by decide) (by omega) (by omega) scope range3 pass3_law
  by_cases e3 : v = -173203028
  · subst v; by_cases k : u = 1688170209
    · exfalso;apply free;unfold Conflict;omega
    · exact bypass u 1688170209 (-173203028) scope k (by unfold SafeSides;decide +kernel)
  by_cases h4 : v ≤ -173199417
  · exact tree_law _ _ _ _ _ (by decide) (by omega) (by omega) scope range4 pass4_law
  by_cases e4 : v = -173199416
  · subst v; by_cases k : u = 1688179031
    · exfalso;apply free;unfold Conflict;omega
    · exact bypass u 1688179031 (-173199416) scope k (by unfold SafeSides;decide +kernel)
  by_cases h5 : v ≤ -173102911
  · exact tree_law _ _ _ _ _ (by decide) (by omega) (by omega) scope range5 pass5_law
  by_cases h6 : v ≤ -172992307
  · exact tree_law _ _ _ _ _ (by decide) (by omega) (by omega) scope range6 pass6_law
  by_cases h7 : v ≤ -172892852
  · exact tree_law _ _ _ _ _ (by decide) (by omega) (by omega) scope range7 pass7_law
  by_cases h8 : v ≤ -172771186
  · exact tree_law _ _ _ _ _ (by decide) (by omega) (by omega) scope range8 pass8_law
  by_cases h9 : v ≤ -172697445
  · exact tree_law _ _ _ _ _ (by decide) (by omega) (by omega) scope range9 pass9_law
  by_cases e9 : v = -172697444
  · subst v; by_cases k : u = 1689405784
    · exfalso;apply free;unfold Conflict;omega
    · exact bypass u 1689405784 (-172697444) scope k (by unfold SafeSides;decide +kernel)
  by_cases h10 : v ≤ -172593339
  · exact tree_law _ _ _ _ _ (by decide) (by omega) (by omega) scope range10 pass10_law
  by_cases h11 : v ≤ -172485668
  · exact tree_law _ _ _ _ _ (by decide) (by omega) (by omega) scope range11 pass11_law
  by_cases h12 : v ≤ -172432141
  · exact tree_law _ _ _ _ _ (by decide) (by omega) (by omega) scope range12 pass12_law
  by_cases e12 : v = -172432140
  · subst v; by_cases k : u = 1690054737
    · exfalso;apply free;unfold Conflict;omega
    · exact bypass u 1690054737 (-172432140) scope k (by unfold SafeSides;decide +kernel)
  by_cases h13 : v ≤ -172337450
  · exact tree_law _ _ _ _ _ (by decide) (by omega) (by omega) scope range13 pass13_law
  omega

theorem exact_law (u v : Int) (row : -173241304 ≤ v ∧ v ≤ -172337450) (g : onGrid scale u v) :
    aligned scale u v ↔ ¬ Conflict u v := by
  refine ⟨?_,aligned_law _ _ row g⟩
  intro h bad
  obtain ⟨x,y,_⟩ := switch_law u v bad
  rcases h with ⟨a,_⟩|⟨_,a⟩
  · exact Int.lt_irrefl _ (Int.lt_trans a x)
  · exact Int.lt_irrefl _ (Int.lt_trans a y)
end OldFineGrid
