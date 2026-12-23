import Repeats
noncomputable section
namespace Window.Exponents
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

/-- A row and a proposed exponent that agree at every prime returning at m. -/
def Matches (m n b : ℕ) := ∀ q : ℕ, q.Prime → 16<q → 2^m ≡ 1 [MOD q] →
    ways n 16 ≡ 2^b [MOD q]

def pool (m d : ℕ) :=
  ((2^m-1).primeFactors.filter (fun q => 16<q ∧ ¬q∣d)).prod id

theorem pool_pos (m d : ℕ) : 0<pool m d := by
  exact prod_pos fun q h => lt_trans (by decide : 0<16) (mem_filter.mp h).2.1

theorem pool_free (m d : ℕ) : (2^37*d^16).Coprime (pool m d) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro q h
  obtain ⟨mem,s,no⟩ := mem_filter.mp h
  have p := Nat.prime_of_mem_primeFactors mem
  have free : q.Coprime 2 := p.coprime_iff_not_dvd.mpr fun dv => by
    have := Nat.le_of_dvd (by decide : 0<(2:ℕ)) dv
    omega
  exact (free.symm.pow_left 37).mul_left ((p.coprime_iff_not_dvd.mpr no).symm.pow_left 16)

theorem join_late (pos : 0<d) (m x y L : ℕ) :
    ∃ n, x≤n ∧ L<n ∧ n ≡ x [MOD 2^37*d^16] ∧ n ≡ y [MOD pool m d] := by
  let a := 2^37*d^16
  let w := pool m d
  obtain ⟨z,t,h⟩ := Nat.chineseRemainder (pool_free m d) x y
  let v := a*w*(L+x+1)
  have upper : L+x+1≤v := Nat.le_mul_of_pos_left _
    (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos pos _)) (pool_pos ..))
  refine ⟨z+v,by omega,by omega,?_,?_⟩
  · exact (Nat.add_modEq_left_iff.mpr ((dvd_mul_right a w).trans (dvd_mul_right _ _))).trans t
  exact (Nat.add_modEq_left_iff.mpr ((dvd_mul_left w a).trans (dvd_mul_right _ _))).trans h

theorem restore (lo : x≤n) (w : n ≡ x [MOD 2^37*d^16]) :
    n ≡ x [MOD d] ∧ ways n 16 ≡ ways x 16 [MOD d] ∧
    ways n 16 ≡ ways x 16 [MOD 2^33] := by
  have x2 := w.of_dvd (dvd_mul_right (2^37) (d^16))
  have xd := w.of_dvd (dvd_mul_left (d^16) (2^37))
  refine ⟨xd.of_dvd (dvd_pow_self _ (by decide)),?_,?_⟩
  · have dv := (Nat.modEq_iff_dvd' lo).mp xd.symm
    have eq := Window.Warning.Odd.ways_shift d 16 x (n-x) dv
    rwa [Nat.add_sub_of_le lo] at eq
  exact (Lift.compare 4 33 n x (x2.of_dvd (by decide))).mpr x2

def Related (m d u v : ℕ) :=
  ∀ q : ℕ, q.Prime → 16<q → 2^m ≡ 1 [MOD q] → q∣d → u ≡ v [MOD q]

theorem masked (size : 0<m) (u : Related m d (ways x 16) (2^b)) (y0 : ways y 16=2^b)
    (h : n ≡ x [MOD d]) (g : n ≡ y [MOD pool m d]) : Matches m n b := by
  intro q p high ret
  by_cases dv : q∣d
  · exact (row_digit p (h.of_dvd dv) high).trans (u q p high ret dv)
  have right := (Nat.modEq_iff_dvd' (Nat.two_pow_pos _)).mp ret.symm
  have mem := Nat.mem_primeFactors.mpr ⟨p,right,Nat.ne_of_gt (Nat.sub_pos_of_lt
    (Nat.one_lt_pow size.ne' (by decide)))⟩
  have sub : q∣pool m d := dvd_prod_of_mem id (mem_filter.mpr ⟨mem,high,dv⟩)
  exact (row_digit p (g.of_dvd sub) high).trans (by rw [y0])

theorem original_power (h : original r) : ∃ n, ways n 16 = 2^r := by
  rcases h with low|rfl
  · exact ⟨r,saturated _ _ low⟩
  exact ⟨33,(odd_half 16).1⟩

theorem fake (large : 33<n) (small : original r)
    (low : ways n 16 ≡ 2^r [MOD 2^33]) : ¬Extra n 16 := by
  intro paid
  have need := Lift.later_power n 16 33 32 (by decide) large (odd_half 16).1 paid
  have tiny : r<33 := by unfold original at small;omega
  exact tiny.not_ge ((Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp
    ((low.dvd_iff (dvd_refl _)).mp need))

end Window.Exponents
