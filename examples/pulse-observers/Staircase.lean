import Plateaus

/- Weight j+1 on the j-th zero-based event. When the final count
   is j, every history of that count must receive the same credit. -/
noncomputable section
namespace Staircase
open Online OnePlateau

def ramp (i : ℕ) : ℝ := (i:ℝ)+1
def tri (n : ℕ) : ℝ := (n:ℝ)*((n:ℝ)+1)/2
def loss (n k p i : ℕ) := min (i-(p+1)) (n-k)

theorem positive (i : ℕ) : 0 ≤ ramp i := by unfold ramp;positivity

theorem triangle (n : ℕ) : tri (n+1) = tri n + n + 1 := by unfold tri;push_cast;ring

theorem mono {i j : ℕ} (h : i≤j) : tri i ≤ tri j := by
  have k : (i:ℝ) ≤ (j:ℝ) := by exact_mod_cast h
  unfold tri
  gcongr

theorem suffix_price {i n : ℕ} (h : i<n) : allowance n ramp i = ramp i := by
  apply le_antisymm
  · exact (suffix ramp h).mp le_rfl i le_rfl h
  · apply (suffix ramp h).mpr
    intro j l _
    unfold ramp
    gcongr

theorem exact_profile {n k p : ℕ} (pk : p<k) (kn : k≤n)
    (i : ℕ) (l : i≤n) :
    profile n k p ramp i = tri i - tri (loss n k p i) := by
  induction i with
  | zero => simp [profile,loss,tri]
  | succ i ih =>
    rw [profile,ih (by omega),triangle,OnePlateau.marginal,suffix_price (show p<n by omega),
      suffix_price (show i<n by omega)]
    by_cases u : p < i ∧ i ≤ p + (n-k)
    · rw [ite_eq_left (show p ≤ i ∧ i ≤ p+(n-k) by omega)]
      have a : loss n k p (i+1) = loss n k p i+1 := by unfold loss;omega
      have b : (loss n k p i:ℝ)+p+1=(i:ℝ) := by
        exact_mod_cast (show loss n k p i+p+1=i by unfold loss;omega)
      rw [a,triangle,ramp]
      linarith
    · have a : loss n k p (i+1) = loss n k p i := by unfold loss;omega
      rw [a]
      split
      · rw [show i=p by omega,ramp];ring
      · rw [ramp];ring

theorem best_at {n k : ℕ} {F : Profile} (kn : k≤n)
    (ok : realizable n k ramp F) {j : ℕ} (u : j≤n) :
    F j ≤ tri j - tri (j-k) := by
  obtain ⟨p,pk,h⟩ := dominates kn ok
  apply (h j u).trans
  rw [exact_profile pk kn j u]
  exact sub_le_sub_left (mono (by unfold loss;omega)) _

theorem all_counts {n k : ℕ} (kp : 0<k) (kn : k≤n) :
    ∃ F, realizable n k ramp F ∧
      ∀ j, j≤n → F j = tri j - tri (j-k) := by
  have l : k-1 < k := by omega
  refine ⟨_,Plateaus.funded l kn (fun i _ => positive i),?_⟩
  intro j hj
  rw [exact_profile l kn j hj,show loss n k (k-1) j = j-k by unfold loss;omega]

theorem every_slot {n k p : ℕ} (pk : p<k) (kn : k≤n) :
    realizable n k ramp (profile n k p ramp) ∧
    profile n k p ramp n = tri n - tri (n-k) := by
  refine ⟨Plateaus.funded pk kn (fun i _ => positive i),?_⟩
  rw [exact_profile pk kn n le_rfl,show loss n k p n=n-k by unfold loss;omega]

/-- All policies optimal at the last count have this form throughout
    the reachable horizon, even if their original increments need not
    have been monotone. -/
theorem all_winners {n k : ℕ} {F : Profile} (kn : k≤n) (ok : realizable n k ramp F) :
    F n = tri n - tri (n-k) ↔
      ∃ p, p<k ∧ ∀ i, i≤n → F i = profile n k p ramp i := by
  constructor
  · intro eq
    obtain ⟨p,pk,h⟩ := comparison kn ok
    have rise (i : ℕ) (l : i<n) :
        profile n k p ramp i - F i ≤ profile n k p ramp (i+1) - F (i+1) := by
      have g := h i l
      rw [profile]
      unfold delta at g
      linarith
    have between (j i : ℕ) (u : i≤j) (l : j≤n) :
        profile n k p ramp i - F i ≤ profile n k p ramp j - F j := by
      induction j with
      | zero => rw [show i=0 by omega]
      | succ j ih =>
        rcases u.eq_or_lt with same|less
        · rw [same]
        exact (ih (by omega) (by omega)).trans (rise j l)
    refine ⟨p,pk,fun i l => ?_⟩
    have a := between i 0 (Nat.zero_le i) l
    have b := between n i l le_rfl
    have z := ((local_iff _ _ _).mp ok.1).1
    rw [profile,z] at a
    rw [(every_slot pk kn).2,eq] at b
    linarith
  · rintro ⟨p,pk,h⟩
    rw [h n le_rfl,(every_slot pk kn).2]

theorem seventeen :
    tri 17 = 153 ∧ tri 17 - tri (17-1) = 17 ∧ tri 17 - tri (17-2) = 33 ∧
    tri 17 - tri (17-4) = 62 ∧ tri 17 - tri (17-8) = 108 ∧
    tri 17 - tri (17-16) = 152 ∧ tri 17 - tri (17-17) = 153 := by norm_num [tri]

theorem fifth_bit :
    (∀ F, realizable 17 (2^4) ramp F → F 17 ≤ 152) ∧
    ∃ F, realizable 17 (2^5) ramp F ∧ F 17 = 153 := by
  constructor
  · intro F h
    have u := best_at (by decide) h (j:=17) le_rfl
    norm_num [tri] at u
    exact u
  · obtain ⟨F,⟨p,r,hr⟩,h⟩ := all_counts (by decide : 0<17) (by decide : 17≤17)
    have e : 17 ≤ 2^5 := by decide
    let z (x : History) := Fin.castLE e (r x)
    have valid : PrivateState.consistent 17 F z := by
      intro x y t l same b
      have hxy : r x = r y := Fin.ext (congrArg (@Fin.val (2^5)) same)
      obtain ⟨a,c⟩ := hr x y t l hxy b
      exact ⟨a,congrArg (Fin.castLE e) c⟩
    exact ⟨F,⟨p,z,valid⟩,by norm_num [h 17 le_rfl,tri]⟩

end Staircase
