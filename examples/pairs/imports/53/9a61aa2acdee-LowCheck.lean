import AfterHalfway

namespace Beyond
open Window.K Window.Warning Window.Center
set_option maxHeartbeats 5000000
set_option maxRecDepth 16384

-- Keep an exact binomial coefficient and partial sum. Test only the low w bits.
def flag (w x : ℕ) : Bool :=
  let u := x % 2^w
  u &&& (u-1) != 0
def visible (w x : ℕ) := flag w x = true
def limit (k : ℕ) := 3*k+13+(k+14)/18

theorem no_power {w z : ℕ} (h : visible w z) (b : ℕ) : z≠2^b := by
  rintro rfl
  unfold visible flag at h
  by_cases l : b<w
  · rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1<2) l)] at h
    simp [Nat.and_two_pow_sub_one_eq_mod] at h
  · have dv := Nat.pow_dvd_pow 2 (show w≤b by omega)
    rw [Nat.mod_eq_zero_of_dvd dv] at h
    simp at h

def ahead (n k : ℕ) (z : ℕ × ℕ) :=
  (z.1*(n+1)/(n+1-k),2*z.2-z.1)

def block (k : ℕ) : ℕ → ℕ → ℕ × ℕ → Bool
  | 0,_,_ => true
  | r+1,n,z => flag 30 z.2 && block k r (n+1) (ahead n k z)

theorem advance {n k : ℕ} (h : k≤n) :
    ahead n k (choose n k,ways n k) = (choose (n+1) k,ways (n+1) k) := by
  apply Prod.ext
  · simp only [ahead,standard_choose]
    exact Nat.div_eq_of_eq_mul_left (by omega) (Nat.choose_mul_succ_eq n k)
  simp only [ahead]
  cases k with
  | zero => simp [zero_limit,choose]
  | succ k =>
    have u : ways (n+1) (k+1) = ways n (k+1) + ways n k := rfl
    rw [u,increment n k]
    omega

theorem check {n k r : ℕ} (le : k≤n) (ok : block k r n (choose n k,ways n k)=true) :
    ∀ j,j<r → visible 30 (ways (n+j) k) := by
  induction r generalizing n with
  | zero => intros;omega
  | succ r ih =>
    rw [block,Bool.and_eq_true,advance le] at ok
    obtain ⟨lit,rest⟩ := ok
    intro j hj
    cases j with
    | zero => exact lit
    | succ j =>
      rw [show n+j.succ=n+1+j by omega]
      exact ih (n:=n+1) (by omega) rest j (by omega)

def start (k : ℕ) (q : ℕ × ℕ) :=
  let v := ahead (2*k+3) k (ahead (2*k+2) k q)
  let c := ((2*k+5)*v.1)/(k+1)-v.1
  (c,v.2+c)

theorem shift (k : ℕ) :
    start k (choose (2*k+2) k, ways (2*k+2) k) =
    (choose (2*(k+1)+2) (k+1),ways (2*(k+1)+2) (k+1)) := by
  unfold start
  rw [advance (by omega : k≤2*k+2)]
  dsimp only
  rw [advance (by omega : k≤2*k+3),show 2*(k+1)+2=2*k+4 by omega,increment]
  have a := adjacent (2*k+4) k
  rw [show 2*k+5=2*k+4+1 by omega,←a,Nat.mul_div_cancel_left _ (Nat.succ_pos k),Nat.add_sub_cancel_left]

def rows : ℕ → ℕ → ℕ × ℕ → Bool
  | 0,_,_ => true
  | r+1,k,z => block k (k+12+(k+14)/18) (2*k+2) z && rows r (k+1) (start k z)

theorem scan {k r : ℕ} (test : rows r k (choose (2*k+2) k,ways (2*k+2) k)=true) :
    ∀ i n, k ≤ i → i < k+r → 2*i+1 < n → n ≤ limit i → visible 30 (ways n i) := by
  induction r generalizing k with
  | zero => intros;omega
  | succ r ih =>
    rw [rows,Bool.and_eq_true,shift] at test
    intro i n lo hi lower upper
    rcases eq_or_lt_of_le lo with rfl|lt
    · unfold limit at upper
      have u := check (by omega) test.1 (n-(2*k+2)) (by omega)
      rwa [Nat.add_sub_of_le lower] at u
    exact ih test.2 i n lt (by omega) lower upper

private theorem from_row (n k : ℕ) (h : (along n k).2 % 2^30=2^29+2^18) :
    ways n k % 2^30=2^29+2^18 := by rwa [along_exact] at h
theorem reading : ways 1239 503 % 2^30 = 2^29 + 2^18 :=
  from_row 1239 503 (by decide +kernel)

private theorem below (z w : ℕ) (residue : z % 2^30 = 2^29+2^18) (h : w<30) :
    ¬visible w z := by
  unfold visible flag
  rw [←Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show w≤30 by omega)),residue,
    Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (show w≤29 by omega)),zero_add,Nat.mod_mod]
  by_cases b : w≤18
  · rw [Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow _ b)]
    decide
  · rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1<2) (by omega : 18<w))]
    decide +kernel

theorem witness (w : ℕ) (h : w<30) : ¬visible w (ways 1239 503) := below _ w reading h
end Beyond
