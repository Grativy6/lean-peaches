import FreePlan

/- A signed perturbation concentrated at one depth. Compensation
   takes place in the same clock cell. Unlike a one-fork change,
   each perturbation alone may have negative intermediate weights.
   Later we check positivity on their sum. -/
noncomputable section
namespace Pulse
open GapWord Pattern Flow Masks Bundle Finset Tilt
variable {w : Rates} {n : ℕ} {v : Word → ℝ}

def zero (n : ℕ) (v : Word → ℝ) :=
  ∀ p : Word, p.length=n → (∑ q ∈ group p, v q)=0

def wave (n : ℕ) (v : Word → ℝ) (u : Word) : ℝ :=
  ∑ p ∈ words n, v p * bias p (Layer.rep (group p)) u

theorem origin (n : ℕ) (p : Word) (e : p ∈ words n) :
    p.length=(Layer.rep (group p)).length ∧ clocks p=clocks (Layer.rep (group p)) := by
  obtain ⟨l,r,f⟩ := belongs (Layer.own (mem_image_of_mem group e)).1
  exact ⟨l.symm,Prod.ext r.symm f.symm⟩

theorem old (u : Word) (l : u.length≤n) : wave n v u=0 := by
  refine sum_eq_zero fun p g => ?_
  rw [Tilt.untouched _ _ (origin n p g).1 _ (l.trans_eq ((membership _ _).mp g).symm),mul_zero]

theorem cancel (h : zero n v) (u : Word) :
    (∑ p∈words n, v p * spike (Layer.rep (group p)) u)=0 := by
  have map : ∀ p ∈ words n, group p ∈ Layer.cells n := fun _ m => mem_image_of_mem _ m
  rw [← sum_fiberwise_of_maps_to map]
  apply sum_eq_zero
  intro S ok
  obtain ⟨_,len,atS⟩ := Layer.own ok
  have inner : (words n).filter (fun p => group p=S)=S := by
    ext p
    rw [mem_filter,membership]
    constructor
    · rintro ⟨_,rfl⟩;exact inside _
    intro m
    rw [← atS] at m
    exact ⟨(belongs m).1.trans len,(same m).trans atS⟩
  rw [inner]
  calc
    _ = ∑ p∈S, v p * spike (Layer.rep S) u := by
      refine sum_congr rfl fun p m => ?_
      rw [← atS] at m
      rw [(same m).trans atS]
    _ = 0 := by
      have t := h _ len
      rw [atS] at t
      rw [← sum_mul,t,zero_mul]

theorem step (h : zero n v) (d : Bool) (u : Word) :
    wave n v (d::u)=wave n v u + sign d * (if u.length=n then v u else 0) := by
  have unit : (∑ p∈words n, v p * spike p u) = if u.length=n then v u else 0 := by
    simp [spike,membership]
  unfold wave
  simp only [bias,mul_add,sum_add_distrib]
  congr 1
  simp_rw [mul_left_comm (v _) (sign d)]
  rw [← mul_sum]
  simp only [mul_sub,sum_sub_distrib,unit,cancel h,sub_zero]

theorem cell (n : ℕ) (v : Word → ℝ) (m r f : ℕ) (l : r≤m) :
    (∑ u ∈ fibre m r f, wave n v u * weight w u)=0 := by
  calc
    _ = ∑ u ∈ fibre m r f, wave n v u * w m r := by
      refine sum_congr rfl fun u g => ?_
      obtain ⟨len,i,_⟩ := (member _ _ _ _).mp g
      rw [weight,len,i]
    _ = 0 := by
      rw [← sum_mul]
      suffices h : (∑ u ∈ fibre m r f, wave n v u)=0 by rw [h,zero_mul]
      unfold wave
      rw [sum_comm]
      refine sum_eq_zero fun p g => ?_
      rw [← mul_sum,invisible _ _ (origin n p g).1 (origin n p g).2 _ _ _ l,mul_zero]

theorem quiet (h : zero n v) (u : Word) (l : u.length=n) (q : GapWord.last u=0) :
    v u = 0 := by
  have e := h u l
  rwa [LiftPlan.isolated q,sum_singleton] at e

end Pulse
