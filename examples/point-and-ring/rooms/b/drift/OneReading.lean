import History
import DriftBank
import BoardWindows

/-! Reduction of finite histories on the minimax transcript. A past
reference must be affordable at its own timestamp. -/
noncomputable section
namespace RingLab.Drift
open Real RingLab.Frame RingLab.Reference Finset
variable {V W x h w L T σ B C d : ℝ}

theorem larger (ok : Funded V W d h B) (more : B≤C) : Funded V W d h C := by
  obtain ⟨n,t,j,pay,total,works⟩ := ok
  exact ⟨n,t,j,pay,total.trans more,works⟩

def One (V W x h σ w L T : ℝ) : Prop :=
  Funded V W x h (bank L T) ∨
    ∃ s R : ℝ, 0≤s ∧ s≤T ∧ 0<R ∧ R≤bank L s ∧ 0<bank L T - retain L T s*R ∧
      Funded V W (min x (σ/√R + w*|T-s|)) h (bank L T - retain L T s*R)

theorem reduce {ι : Type} [Fintype ι] (t j : ι → ℝ)
    (hv : 0<V) (hw : 0≤W) (hx : 0≤x) (hh : 0<h) (hs : 0<σ) (rate0 : 0≤w)
    (past : ∀ i, 0≤t i ∧ t i≤T) (cash : ∀ i, 0<j i ∧ j i≤bank L (t i))
    (live : 0<bank L T-∑ i, retain L T (t i)*j i)
    (ok : Funded V W (radius w T x t (fun i => σ/√(j i))) h
       (bank L T-∑ i, retain L T (t i)*j i)) : One V W x h σ w L T := by
  have pos (i : ι) (_ : i ∈ univ) : 0 ≤ retain L T (t i)*j i :=
    mul_nonneg (exp_pos _).le (cash i).1.le
  rcases winner (w:=w) (T:=T) (x:=x) (t:=t) (e:=fun i => σ/√(j i)) with prior|⟨i,best⟩
  · rw [prior] at ok
    exact Or.inl (larger ok (sub_le_self _ (sum_nonneg pos)))
  have le := single_le_sum pos (mem_univ i)
  have more := sub_le_sub_left le (bank L T)
  have p := live.trans_le more
  refine Or.inr ⟨t i,j i,(past i).1,(past i).2,(cash i).1,(cash i).2,p,?_⟩
  rw [←best] at ok
  have jp := (cash i).1
  exact more_precise hv hw hh (le_min hx (by positivity)) (min_le_right ..) p (larger ok more)

theorem lossless_best (hv : 0<V) (hw : 0≤W) (hx : 0≤x) (hh : 0<h) (hs : 0<σ)
    (hl : 0≤L) (drift : 0≤w) (ht : 0≤T) (ok : One V W x h σ w L T) :
    Possible V W x h σ (bank 0 T) := by
  rcases ok with free|⟨s,R,a,b,p,c,live,paid⟩
  · exact Or.inl (larger free (total_le hl ht))
  have more := leftover hl a b c
  have balance := live.trans_le more
  refine Or.inr ⟨R,p,sub_pos.mp balance,?_⟩
  apply more_precise hv hw hh (le_min hx (by positivity)) _ balance (larger paid more)
  exact min_le_min le_rfl (le_add_of_nonneg_right (by positivity))

theorem original_gap (hl : 0≤L) (drift : 0≤w) :
    let u := v 1 (width 2 0.5 0.75) 2 0
    ¬One u u Windows.prior 0.00093 0.01 w L 0.75 := by
  let u := v 1 (width 2 0.5 0.75) 2 0
  have hp : 0 < u := by unfold u v ω width; positivity
  intro _ ok
  have possible := lossless_best hp hp.le (by unfold Windows.prior; positivity)
    (by norm_num) (by norm_num) hl drift (by norm_num) ok
  rw [bank,Leak.lossless _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)] at possible
  rw [show (1:ℝ)/2=0.5 by norm_num] at possible
  exact Windows.board_one_zero_one.2.1 ⟨by norm_num,possible⟩

#print axioms reduce
#print axioms lossless_best
#print axioms original_gap
end RingLab.Drift
