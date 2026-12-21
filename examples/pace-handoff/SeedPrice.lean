import PaceEngine

/- The reader can decide first and count cases afterward. The
   number of equal-weight units prices the initial split. -/
noncomputable section
namespace SeedPrice
open Pattern Flow Pace Lever LeverMotion LeverUnique PaceTrial PaceEngine TwoEnds
variable {n t D : ℕ} {x : ℝ} {w : Rates}

theorem invoice (p : 1≤n) (a : 0<x) (b : 2*x≤1) (f : first n t) (run : Runs n x w) :
    w (t+1) 0=1-2*x ∧ (2:ℝ)^t*w (t+1) (t+1)=2*x ∧
    ∀ i, 0<i → i<t+1 → w (t+1) i=0 := by
  have eq := forced run (forward a b p f)
  refine ⟨(result a b p f run).2 _ le_rfl,?_,?_⟩
  · rw [eq _ _ le_rfl,arrives,mul_left_comm,Flow.inverse,mul_one]
  intro i l u
  rw [eq _ _ u.le]
  exact late _ (by omega) l u.ne

theorem integers (p : 1≤n) (a : 0<x) (b : 2*x≤1) (f : first n t) (run : Runs n x w) :
    present w t D ↔ ∃ i j : ℕ, 0<i ∧ 0<j ∧ D=2^t*i+j ∧ (D:ℝ)*(1-2*x)=j := by
  obtain ⟨quiet,move,empty⟩ := invoice p a b f run
  constructor
  · intro paid
    obtain ⟨j,h⟩ := paid.2.1.2 0 (by omega)
    obtain ⟨i,u⟩ := paid.2.1.2 (t+1) le_rfl
    have l : (0:ℝ)<D := by exact_mod_cast paid.2.1.1
    refine ⟨i,j,?_,?_,?_,by rwa [← quiet]⟩
    · exact_mod_cast (show (0:ℝ)<i by rw [← u]; exact mul_pos l paid.2.2.2)
    · exact_mod_cast (show (0:ℝ)<j by rw [← h]; exact mul_pos l paid.2.2.1)
    have total : (D:ℝ)=(2:ℝ)^t*i+j := by
      rw [← u,← h,quiet,← mul_assoc,mul_comm ((2:ℝ)^t),mul_assoc,move]
      ring
    exact_mod_cast total
  rintro ⟨i,j,v,l,bill,h⟩
  have d : 0<D := by omega
  have pay : (D:ℝ)*w (t+1) (t+1)=i := by
    apply mul_left_cancel₀ (by positivity : (2:ℝ)^t ≠ 0)
    have cost : (D:ℝ)=(2:ℝ)^t*i+j := by exact_mod_cast bill
    rw [mul_left_comm,move]
    linarith
  refine ⟨run.legal,⟨d,?_⟩,?_,(result a b p f run).1.1⟩
  · intro u r
    rcases eq_or_lt_of_le r with g|g
    · exact ⟨i,by rw [g,pay]⟩
    by_cases z : u=0
    · exact ⟨j,by rw [z,quiet,h]⟩
    exact ⟨0,by rw [empty u (by omega) g,mul_zero,Nat.cast_zero]⟩
  rw [quiet]
  exact pos_of_mul_pos_right (h ▸ (by exact_mod_cast l : (0:ℝ)<j)) (Nat.cast_nonneg D)

theorem cheapest_seed (p : 1≤n) (a : 0<x) (b : 2*x≤1) (f : first n t) (run : Runs n x w) :
    optimum n w t (capacity t) ↔ (capacity t:ℝ)*(1-2*x)=1 := by
  constructor
  · intro g
    have y := (no_more g).2.2 (t+1) le_rfl
    rw [← (invoice p a b f run).1,y,mul_one_div_cancel]
    unfold capacity
    positivity
  intro eq
  have paid := (integers p a b f run (D:=capacity t)).mpr
    ⟨1,1,by decide,by decide,by simp [capacity],by simpa using eq⟩
  exact cheapest.mpr ⟨f,paid,rfl⟩

theorem scale_17 (run : Runs 16 (1/4) w) :
    present w 18 524288 ∧ (∀ D, present w 18 D → 524288≤D) := by
  have e := fun D => integers (by decide) (by norm_num : (0:ℝ)<1/4)
    (by norm_num) choice run (D:=D)
  constructor
  · exact (e _).mpr ⟨1,262144,by decide,by decide,by decide,by norm_num⟩
  intro d g
  obtain ⟨i,j,u,_,r,s⟩ := (e d).mp g
  have v : (d:ℝ)=2*j := by linarith
  have h : d=2*j := by exact_mod_cast v
  norm_num at r
  omega

end SeedPrice
