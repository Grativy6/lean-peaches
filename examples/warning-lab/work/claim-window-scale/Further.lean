import Measured
namespace Window.Scale
open Window.EvenRoot Window.Turn Window.K Window.Warning

theorem too_long {m v w a : ℕ} (one : depth m=1)
    (rate : ¬Price m a) (excess : v+credit m<m*w+(a+1)) :
    ¬Room m v w := by
  rintro ⟨_,_,_,j,d,t,u,h⟩
  rw [one,mul_one] at u
  have le : j≤a := by omega
  have c := positive_scale m
  apply rate
  exact (show 7* |firstSign m| ≤5*D m*2^j from t).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by decide) le) (by positivity))

theorem limits_of_test :
    ¬Room 9 33554432 3728264 ∧ ¬Room 10 33554432 3355439 := by
  obtain ⟨_,_,_,x,a,g⟩ := setup18
  obtain ⟨_,_,_,y,b,h⟩ := setup20
  exact ⟨too_long a x (by rw [g];decide),
    too_long b y (by rw [h];decide)⟩

def Late (m n : ℕ) := Extra n (2*m) ∧ n≠2*(2*m)+1

theorem initial_done {m n : ℕ} (choice : m=9 ∨ m=10) (h : Late m n) : 2^33554432≤n := by
  have k : 2*m=18 ∨ 2*m=20 := by omega
  exact le_of_not_gt fun l => h.2 ((both n _ k l).mp h.1)

theorem farther {m n r b c v w : ℕ} (space : Room m v w)
    (lo : 2^v≤n) (lt : n<r) (h : ways n (2*m)=2^b)
    (f : ways r (2*m)=2^c) (par : b%2=c%2) :
    n*2^w≤r := by
  obtain ⟨p,t,sq,a,d,pr,k,budget⟩ := space
  by_contra! near
  have u := sharp_spread (by omega : 2≤2*m) (by omega)
    (sq.trans lo) lt.le near h f par
  have q := same_parity p h f lt.le (pay p t pr lo k) (inc p lt h f) par
  rw [Nat.mul_assoc] at u
  omega

theorem across {m v w a : ℕ} (p : 0<m) (setup : Room m v w)
    (pr : Price m a) (av : a≤v)
    {n r b c : ℕ} (lo : 2^v≤n) (lt : n<r) (h : ways n (2*m)=2^b)
    (f : ways r (2*m)=2^c) (par : b%2=c%2) :
    b+2*(v-a+credit m+1)≤c ∧ n*2^w≤r :=
  ⟨same_parity p h f lt.le (linear_pay p setup.ready pr lo (by omega)) (inc p lt h f) par,
    farther setup lo lt h f par⟩

theorem gap18 {n r b c : ℕ} (late : Late 9 n) (lt : n<r)
    (h : ways n 18=2^b) (f : ways r 18=2^c) (par : b%2=c%2) :
    b+67108752≤c ∧ n*2^3728263≤r := by
  obtain ⟨_,_,pr,_,_,g⟩ := setup18
  have s := across (by decide) room18 pr (by decide) (initial_done (.inl rfl) late) lt h f par
  rw [g] at s
  exact s

theorem gap20 {n r b c : ℕ} (late : Late 10 n) (lt : n<r)
    (h : ways n 20=2^b) (f : ways r 20=2^c) (par : b%2=c%2) :
    b+67108766≤c ∧ n*2^3355438≤r := by
  obtain ⟨_,_,pr,_,_,g⟩ := setup20
  have s := across (by decide) room20 pr (by decide) (initial_done (.inr rfl) late) lt h f par
  rw [g] at s
  exact s

end Window.Scale
