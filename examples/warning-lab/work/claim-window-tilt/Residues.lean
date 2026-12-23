import Spacing
namespace Window.Turn
open Window.K Window.Warning

theorem scaled_equal {k p n m b c g : ℕ} (a : ways n k=2^b) (z : ways m k=2^c)
    (eq : c=b+p*g) :
    poly k (shift k m)=((2:ℤ)^g)^p*poly k (shift k n) := by
  rw [at_center,at_center,z,a,eq,Nat.pow_add,Nat.mul_comm p g,Nat.pow_mul]
  push_cast
  ring

theorem exponent_grows {k n m b c : ℕ} (pos : 0<k) (l : n<m)
    (a : ways n k=2^b) (p : ways m k=2^c) : b<c := by
  have mono : StrictMono (fun i => ways i k) :=
    strictMono_nat_of_lt_succ fun i => grows i k pos
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by rw [←a,←p];exact mono l)

theorem factor {b c k : ℕ} (lt : b<c) (eq : b%k=c%k) :
    ∃ g, 0<g ∧ c=b+k*g := by
  obtain ⟨g,h⟩ := (Nat.modEq_iff_dvd' lt.le).mp eq
  have p : 0<g := Nat.pos_of_ne_zero (by intro e;rw [e,mul_zero] at h;omega)
  exact ⟨g,p,by omega⟩

theorem far_center {k n m : ℕ} (l : n<m) (h : threshold k≤shift k n) :
    threshold k≤shift k m := by unfold shift at *;omega

theorem two_powers {k n m b c : ℕ} (lo : 2≤k) (l : n<m)
    (hi : threshold k≤shift k n) (a : ways n k=2^b) (p : ways m k=2^c)
    (eq : b%k=c%k) :
    ∃ g : ℕ, 0<g ∧ c=b+k*g ∧
      (shift k m>2^g*shift k n ↔ k≤23) ∧
      (shift k m<2^g*shift k n ↔ 23<k) ∧
      shift k n^(start k-1)<cost k*2^g ∧
      shift k n^start k < 2*cost k*shift k m := by
  obtain ⟨g,u,e⟩ := factor (exponent_grows (by omega) l a p) eq
  have step : (2:ℤ)≤2^g :=
    (by simpa using pow_le_pow_right₀ (by decide : (1:ℤ)≤2) (show 1≤g from u))
  have rel := scaled_equal a p e
  obtain ⟨x,y⟩ := relative lo hi (far_center l hi) step rel
  exact ⟨g,u,e,x,y,separation lo hi (far_center l hi) step rel⟩

-- This makes the bound apply directly to the warning predicate, with
-- the exponents read from the counts instead of supplied witnesses.
theorem actual_pair {k n m : ℕ} (lo : 2≤k) (l : n<m)
    (hi : threshold k≤shift k n) (a : Extra n k) (p : Extra m k)
    (same : (ways n k).log2%k=(ways m k).log2%k) :
    shift k n^start k < 2*cost k*shift k m := by
  obtain ⟨_,b,h⟩ := (power_iff _ _).mp a
  obtain ⟨_,c,t⟩ := (power_iff _ _).mp p
  rw [h,t,Nat.log2_two_pow,Nat.log2_two_pow] at same
  obtain ⟨_,_,_,_,_,_,y⟩ := two_powers lo l hi h t same
  exact y

theorem cubic_pair {n m b c : ℕ} (l : n<m)
    (hi : threshold 23≤shift 23 n) (a : ways n 23=2^b) (p : ways m 23=2^c)
    (same : b%23=c%23) : shift 23 n^3 < 340032*shift 23 m := by
  obtain ⟨_,_,_,_,_,_,y⟩ := two_powers (by decide : 2≤23) l hi a p same
  rw [cost,lead,show start 23=3 by rfl,twenty_three.2.2] at y
  exact y

end Window.Turn
