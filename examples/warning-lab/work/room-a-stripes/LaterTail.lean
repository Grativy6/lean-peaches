import LaterCounts

noncomputable section
namespace Stripes.Share
open Density Frequency Finset Run Seeds Deep Reflection Window.Settling
open Window.Roots (places)
open scoped Classical

variable {A a n b x y k l z e m q i j r u v t d p D X N : ℕ}

open Filter Topology

def tail (N : ℕ) : ℝ := 1/2^(2^(37+N):ℕ)
def total : ℝ := ⨆ N, through N

theorem positive (i : ℕ) : 0 < gain i := by
  have low : 0 < rest i := (by have := sizes i;omega)
  unfold gain
  positivity

theorem monotone : Monotone through := by
  intro m n le
  exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_right (Nat.mul_le_mul_left 6 le))
    (fun i _ _ => (positive i).le)

theorem more (pos : 1 ≤ N) : through N < through (N+1) := by
  rw [step pos]
  have present : (Ico (6*N) (6*(N+1))).Nonempty :=
    ⟨6*N,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
  exact lt_add_of_pos_right _ (sum_pos (fun i _ => positive i) present)

theorem next_width (pos : 1 ≤ N) (mem : i ∈ Ico (6*N) (6*(N+1))) :
    2^(N+38) ≤ price i := by
  obtain ⟨low,hi⟩ := mem_Ico.mp mem
  have eq : lengthAt i=N+40 := by unfold lengthAt;omega
  have big := outside_range (by omega : 41 ≤ lengthAt i)
  rw [show lengthAt i-1=N+38+1 by omega,pow_succ] at big
  have := cost_bound i
  unfold price;omega

theorem shrink (N : ℕ) : 2*tail (N+1) ≤ tail N := by
  have big := Nat.two_pow_pos (N+37)
  have eq : 37+(N+1)=N+37+1 := by omega
  unfold tail
  rw [eq,Nat.add_comm 37 N,pow_succ 2 (N+37),← mul_div_assoc,mul_one,div_le_div_iff₀
    (by positivity) (by positivity),one_mul,mul_comm,← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem gap (pos : 1 ≤ N) : 2*(through (N+1)-through N) ≤ tail N := by
  rw [step pos,add_sub_cancel_left]
  have part : (∑ i ∈ Ico (6*N) (6*(N+1)), gain i) ≤
      6*(4/(2:ℝ)^(2^(N+38):ℕ)) := by
    have h := sum_le_sum (s:=Ico (6*N) (6*(N+1))
      ) (fun i hi => show gain i ≤ 4/(2:ℝ)^(2^(N+38):ℕ) from
        div_le_div₀ (by norm_num) (by exact_mod_cast (sizes i).2)
          (by positivity) (pow_le_pow_right₀ (by norm_num) (next_width pos hi)))
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show 6*(N+1)-6*N=6 by omega,
      Nat.cast_ofNat] at h
    exact h
  apply (mul_le_mul_of_nonneg_left part (by norm_num : (0:ℝ) ≤ 2)).trans
  have cap : 6 ≤ 2^(N+37) := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3 ≤ N+37)
    omega
  rw [tail,Nat.add_comm 37 N,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have bound : (2:ℝ)*(6*4) ≤ 2^6 := by norm_num
  apply (mul_le_mul_of_nonneg_right bound (by positivity : (0:ℝ) ≤ 2^(2^(N+37):ℕ))).trans
  rw [← pow_add,show N+38=N+37+1 by omega,pow_succ 2 (N+37)]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem upper (pos : 1 ≤ N) (m : ℕ) : through m ≤ through N+tail N := by
  rcases le_total m N with lo|hi
  · exact (monotone lo).trans (le_add_of_nonneg_right (by unfold tail;positivity))
  have chain : through m+tail m ≤ through N+tail N := by
    induction m,hi using Nat.le_induction with
    | base => exact le_rfl
    | succ i ge ih =>
      linarith only [ih,gap (pos.trans ge),shrink i]
  exact (le_add_of_nonneg_right (by unfold tail;positivity : 0 ≤ tail m)).trans chain

theorem bounded : BddAbove (Set.range through) := by
  refine ⟨through 1+tail 1,?_⟩
  rintro _ ⟨n,rfl⟩
  exact upper le_rfl n

theorem enclosure (pos : 1 ≤ N) :
    through N < total ∧ total ≤ through N+tail N :=
  ⟨lt_of_lt_of_le (more pos) (le_ciSup bounded _),ciSup_le (upper pos)⟩

end Stripes.Share
