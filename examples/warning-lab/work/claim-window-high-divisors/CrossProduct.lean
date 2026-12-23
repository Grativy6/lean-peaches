import WiderMeter
noncomputable section
namespace Window.High
open Finset Window.Block Window.K Window.Warning

variable {u m i : ℕ}

theorem normal_part (hu : 1≤u) (p : 0 < i) (hi : i < 2^(u+1)) (ne : i≠2^u) :
    ∃ f : R, ∀ x : ℕ, part (((2^u*x:ℕ)):R) i = 2*(x:R)*f := by
  have miss : ¬2^u∣i := by
    rintro ⟨a,ha⟩
    have b : a < 2 := Nat.lt_of_mul_lt_mul_left (by
      rw [←ha,←Nat.pow_succ];exact hi : 2^u*a < 2^u*2)
    rcases (by omega : a=0 ∨ a=1) with rfl|rfl
    · simp at ha;omega
    · simp at ha;exact ne ha
  have d := small_dvd i (u-1) (by rwa [Nat.sub_add_cancel hu])
  obtain ⟨f,h⟩ := d
  refine ⟨f,fun x => ?_⟩
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr p.ne' : (i:R)≠0)
  have hx := wider_mul (2^u*x) i u (dvd_mul_right _ _) p hi
  rw [hx,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show (2:R)^u=2*2^(u-1) by
        rw [←pow_succ',Nat.sub_add_cancel hu],h]
  ring

theorem crossing (u x : ℕ) : part ((2^u*x:ℕ):R) (2^u) = (x:R) := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.two_pow_pos u).ne' : ((2^u:ℕ):R)≠0)
  rw [wider_mul _ _ u (dvd_mul_right _ _) (Nat.two_pow_pos _)
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)),Nat.cast_mul]

def gate (u m x : ℕ) : R := if 2^u≤m then 1-(x:R) else 1

theorem product_track (hu : 1≤u) (hi : m < 2^(u+1)) (x y : ℕ) :
    ∃ a b : R, One a ∧ One b ∧ 2*((x:R)-y)∣a-b ∧
      run (2^u*x) 0 m=gate u m x*a ∧ run (2^u*y) 0 m=gate u m y*b := by
  induction m with
  | zero =>
    refine ⟨1,1,?_,?_,?_,?_,?_⟩ <;> simp [Block.One,run,gate]
  | succ m ih =>
    obtain ⟨a,b,oa,ob,d,fa,fb⟩ := ih (by omega)
    have step (j : ℕ) : run (2^u*j) 0 (m+1)=
        run (2^u*j) 0 m*(1-part ((2^u*j:ℕ):R) (m+1)) := by
      rw [run,prod_range_succ,Nat.zero_add];rfl
    rw [step,step y,fa,fb]
    by_cases eq : m+1=2^u
    · have h : ¬2^u≤m := by omega
      refine ⟨a,b,oa,ob,d,?_,?_⟩ <;>
        rw [gate,ite_eq_right h,gate,ite_eq_left (by omega),eq,crossing,one_mul,mul_comm]
    obtain ⟨f,h⟩ := normal_part hu (Nat.succ_pos m) hi eq
    have ge (j : ℕ) : gate u (m+1) j=gate u m j := by
      unfold gate;simp only [show 2^u≤m+1 ↔ 2^u≤m by omega]
    have o (j : ℕ) : Block.One (1-2*(j:R)*f) := ⟨-(j*f),by ring⟩
    rw [h,h y,ge,ge y,mul_assoc,mul_assoc (gate u m y)]
    refine ⟨_,_,oa.mul (o x),ob.mul (o y),?_,rfl,rfl⟩
    obtain ⟨c,e⟩ := d
    refine ⟨c*(1-2*(x:R)*f)-b*f,?_⟩
    linear_combination (1-2*(x:R)*f)*e

theorem passed (hu : 1≤u) (lo : 2^u≤m) (hi : m < 2^(u+1)) (x y : ℕ) :
    ∃ a b : R, One a ∧ One b ∧ 2*((x:R)-y)∣a-b ∧
      run (2^u*x) 0 m=(1-x)*a ∧ run (2^u*y) 0 m=(1-y)*b := by
  simpa only [gate,ite_eq_left lo] using product_track hu hi x y

end Window.High
