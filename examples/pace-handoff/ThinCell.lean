import Concentrate

/- In the hardest cell all cases have the same change count.
   The late hold is pinned to one unit by both of its parent clocks.
   The remaining units therefore require another actual history. -/
noncomputable section
namespace ThinCell
open Pattern GapWord Hidden Finset Masks TwoPaths PaceMass
variable {N : ℕ} {w : Rates} {μ : Tree}

def group (N : ℕ) := fibre (N+3) (N+3) (N+2)
def copies (N : ℕ) (μ : Tree) (p : Word) : ℝ :=
  (TwoEnds.capacity (N+3):ℝ)*μ (true::p)
def supported (N : ℕ) (μ : Tree) := (group N).filter (fun p => 0<copies N μ p)

theorem first_mem (N) : first N ∈ group N :=
  (member _ _ _ _).mpr ⟨(width N).1,congrArg Prod.fst (report N).1,congrArg Prod.snd (report N).1⟩

theorem recent_mem (N) : recent N ∈ group N :=
  (member _ _ _ _).mpr ⟨(width N).2,congrArg Prod.fst (report N).2,congrArg Prod.snd (report N).2⟩

theorem size (N) : (group N).card=N+2 := by
  rw [group,number _ _ _ le_rfl,ways]
  exact Nat.choose_succ_self_right (N+1)

theorem total (h : Shows μ w) (a : TwoEnds.present w (N+3) (TwoEnds.capacity (N+3))) :
    ∑ p ∈ group N, copies N μ p=(N:ℝ)+2 := by
  simp only [copies,← mul_sum]
  have v := packets (f:=N+2) h a (le_refl (N+3))
  rw [ways,Nat.choose_succ_self_right] at v
  unfold group
  rw [← PaceMass.moving,v]
  push_cast
  ring

theorem recent_fixed (h : Shows μ w)
    (a : TwoEnds.present w (N+3) (TwoEnds.capacity (N+3))) :
    copies N μ (recent N)=1 := by
  let q := false::List.replicate (N+1) true
  have z : ways (last q) (changes q)=1 := by
    simp [q,last,changes,all_changes,List.replicate_succ,Pattern.diagonal]
  have same : μ (recent N)=weight w (recent N) := unique_children h a.1 q z true
  have absent : weight w (false::recent N)=0 := by
    rw [weight,last,List.length_cons,(width N).2,
      show last (recent N)=N+3 from congrArg Prod.fst (report N).2,Endpoints.at_first a le_rfl]
    simp
  have stop : μ (false::recent N)=0 := by
    by_contra e
    exact (Hidden.positive h (lt_of_le_of_ne (h.nonneg _) (Ne.symm e))).ne' absent
  rw [h.fork,cylinder a.1,stop,absent,zero_add,zero_add] at same
  rw [copies,same,weight,List.length_cons,last,(width N).2,final_unit a]

theorem lower (h : Shows μ w)
    (a : TwoEnds.present w (N+3) (TwoEnds.capacity (N+3))) :
    2≤(supported N μ).card := by
  have g := recent_fixed h a
  have mem : recent N ∈ supported N μ :=
    mem_filter.mpr ⟨recent_mem N,by rw [g];norm_num⟩
  by_contra! low
  have cut := card_le_one.mp (by omega : (supported N μ).card≤1)
  have rest : ∀ p∈group N, p≠recent N → copies N μ p=0 := by
    intro p m e
    have z : 0≤copies N μ p := mul_nonneg (Nat.cast_nonneg _) (h.nonneg _)
    by_contra q
    exact e (cut _ (mem_filter.mpr ⟨m,lt_of_le_of_ne z (Ne.symm q)⟩) _ mem)
  have t := total h a
  rw [sum_eq_single_of_mem (recent N) (recent_mem N) rest,g] at t
  linarith [(Nat.cast_nonneg (α:=ℝ) N)]

end ThinCell
