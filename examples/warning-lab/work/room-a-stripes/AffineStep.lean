import AffineTail

noncomputable section
namespace Stripes.BorrowTime
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling Lifted Reflection

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

/-- Move the denominator by d and allow its numerator to change
    too. The three terms below pay separately for that change. -/
theorem second_difference {X Y Z d : ℚ} (low : X≠0) (mid : Y≠0) (top : Z≠0)
    (e : Y=X+d) (g : Z=Y+d) (u v w : ℚ) :
    (w/Z-v/Y)-(v/Y-u/X) =
      ((w-v)-(v-u))/Z - 2*d*(v-u)/(Z*Y) + 2*d^2*u/(X*Y*Z) := by
  field_simp
  rw [g,e]
  ring

theorem affine_term (p : Prefix A a n) (lt : j < A) (dv : 2^n ∣ z)
    (t x : ℕ) :
    let g (i : ℕ) := (w (x+z*i) j:ℚ)/(((A+2^n*i:ℕ):ℚ)-j)
    High ((g (t+2)-g (t+1))-(g (t+1)-g t)) (2*(n:ℤ)-27) := by
  obtain ⟨u,low,price⟩ := natural_difference lt.ne'
  rw [max_eq_left lt.le] at low
  have cost := margin p lt price
  have below := Nat.log_lt_of_lt_pow (by omega : A≠0) p.limits.2.2.2.1
  have all (i : ℕ) : Exact (((A+2^n*i:ℕ):ℚ)-j) u := by
    push_cast
    exact Stripes.Continue.shifted price (by omega) i
  have X := all t
  have Y := all (t+1)
  have Z := all (t+2)
  have top : Exact (2:ℚ) 1 := by simpa using pow_cost 1 1
  have scale : Exact ((2:ℚ)^n) n := by simpa using pow_cost n 1
  have weight0 : High (w (x+z*t) j:ℚ) j := by
    by_cases inside : j ≤ x+z*t
    · exact (weight inside).high.of_le (by omega)
    simp [w,High,Nat.choose_eq_zero_of_lt (by omega : x+z*t < j)]
  have move := weight_diff (by omega : x+z*t ≤ z+(x+z*t))
    (by simpa : 2^n ∣ z+(x+z*t)-(x+z*t)) j
  have double := high_int.mpr (Parity.second_weight dv j (x+z*t))
  rw [Int.cast_sub,Int.cast_sub,Int.cast_sub] at double
  dsimp only
  rw [second_difference X.ne Y.ne Z.ne (d:=(2:ℚ)^n)
    (by push_cast;ring) (by push_cast;ring)]
  rw [show x+z*(t+1)=z+(x+z*t) by ring,show x+z*(t+2)=z+(z+(x+z*t)) by ring]
  exact ((double.div Z).of_le (by omega) |>.sub
    ((((top.mul scale).high.mul move).div (Z.mul Y)).of_le (by omega))).add
      ((((top.mul scale.sq).high.mul weight0).div ((X.mul Y).mul Z)).of_le (by omega))

def walk (A n x z t : ℕ) := part A (A+2^n*t) (x+z*t)

theorem affine_sum (p : Prefix A a n) (dv : 2^n ∣ z) (t x : ℕ) :
    High ((walk A n x z (t+2)-walk A n x z (t+1))-
      (walk A n x z (t+1)-walk A n x z t)) (2*(n:ℤ)-27) := by
  unfold walk part
  simp only [← sum_sub_distrib]
  exact High.sum fun _ hi => affine_term p (mem_range.mp hi) dv t x

theorem line (p : Prefix A a n) (dv : 2^n ∣ z)
    (first : High (moment A x 1) (2*(n:ℤ)-27))
    (next : High (moment (A+2^n) (x+z) 1) (2*(n:ℤ)-27)) (t : ℕ) :
    High (walk A n x z t) (2*(n:ℤ)-27) := by
  have start : High (walk A n x z 0) (2*(n:ℤ)-27) := by
    simpa [walk] using first.sub (tail p p le_rfl x)
  have second : High (walk A n x z 1) (2*(n:ℤ)-27) := by
    simpa [walk] using next.sub (tail p p.next (Nat.le_succ _) (x+z))
  have both (j : ℕ) :
      High (walk A n x z j) (2*(n:ℤ)-27) ∧ High (walk A n x z (j+1)) (2*(n:ℤ)-27) := by
    induction j with
    | zero => exact ⟨start,second⟩
    | succ j ih =>
      have more := (affine_sum p dv j x).add (ih.2.sub ih.1)
      rw [sub_add_cancel] at more
      exact ⟨ih.2,by simpa using more.add ih.2⟩
  exact (both t).1

end Stripes.BorrowTime
