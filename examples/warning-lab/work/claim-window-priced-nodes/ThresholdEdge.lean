import BothDirections
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

def twoNodes (c : ℕ) : Finset ℕ := {0,2^(c+1)}

theorem two_cost (c : ℕ) :
    rent (twoNodes c) 0=c+1 ∧ rent (twoNodes c) (2^(c+1))=c+1 ∧
    radius (twoNodes c) 0=c+2 ∧ radius (twoNodes c) (2^(c+1))=c+2 := by
  have nz := (Nat.two_pow_pos (c+1)).ne'
  have v : common (2^(c+1)) 0=c+1 := by
    have h : HasDepth (2^(c+1)) (c+1) := by
      rw [HasDepth,Nat.pow_dvd_pow_iff_le_right (by decide : 1<2),
          Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)]
      omega
    rw [common,apart,Nat.sub_zero,Nat.zero_sub,add_zero,trailing_of_depth h]
  have b : (twoNodes c).erase (2^(c+1))={0} := by
    rw [twoNodes,Finset.erase_insert_of_ne nz.symm,erase_singleton,insert_empty_eq]
  have a : (twoNodes c).erase 0={2^(c+1)} := by
    rw [twoNodes,erase_insert (by simp [nz.symm])]
  simp [rent,radius,a,b,v,common_symm 0]

theorem before_edge (c : ℕ) :
    (∀ i∈twoNodes c, Passes (rootsAt (twoNodes c)) (2*c+1) i) ∧
    Observed (twoNodes c) (lengths (twoNodes c) (2*c+1)) (2^c) ∧
    ¬ Passes (rootsAt (twoNodes c)) (2*c+1) (2^c) := by
  have h := (two_cost c).1
  have nz := (Nat.two_pow_pos (c+1)).ne'
  refine ⟨fun i hi => by rw [Passes,vanishes hi];exact dvd_zero _,
    ⟨0,by simp [twoNodes],?_⟩,?_⟩
  · rw [lengths,h,show 2*c+1-(c+1)=c by omega]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  · rw [Passes,product_at,twoNodes,Finset.prod_pair nz.symm,Nat.cast_zero,
       Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,sub_zero,pow_succ (2:R) c,
       show (2:R)^c-2^c*2=-(2:R)^c by ring,mul_neg,dvd_neg,←pow_add,
       show c+c=2*c by omega]
    have p : Exact ((2:R)^(2*c)) (2*c) := ⟨dvd_refl _,dvd_refl _⟩
    rw [p.iff_dvd];omega

theorem touching_edge (c : ℕ) :
    (∀ n, Passes (rootsAt (twoNodes c)) (2*c+2) n ↔ n≡0 [MOD 2^(c+1)]) ∧
    ¬Separated (twoNodes c) (lengths (twoNodes c) (2*c+2)) := by
  obtain ⟨v,y,r,_⟩ := two_cost c
  have minsize : Room (twoNodes c) (2*c+2) := by
    intro i hi j hj
    have l := pair_le_rent hj
    have p : rent (twoNodes c) i=c+1 := by
      simp only [twoNodes,mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl <;> assumption
    omega
  have i0 : 0∈twoNodes c := by simp [twoNodes]
  refine ⟨?_,fun sep => ?_⟩
  · intro n
    rw [low_iff (roots_monic _) (roots_degree _) ⟨_,i0⟩
      (fun _ hi => by rw [Passes,vanishes hi];exact dvd_zero _) minsize]
    have touched : 2^(c+1)≡0 [MOD 2^(c+1)] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
    constructor
    · rintro ⟨i,hi,h⟩
      simp only [twoNodes,mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · rwa [lengths,v,show 2*c+2-(c+1)=c+1 by omega] at h
      · rw [lengths,y,show 2*c+2-(c+1)=c+1 by omega] at h
        exact h.trans touched
    · intro e;exact ⟨0,i0,by rw [lengths,v,show 2*c+2-(c+1)=c+1 by omega];exact e⟩
  · have u := sep 0 i0
    rw [lengths,v,r] at u
    omega

end Window.Addresses
