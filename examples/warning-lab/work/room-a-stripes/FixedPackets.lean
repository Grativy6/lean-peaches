import FixedLinear
import LongWalk

noncomputable section
namespace Stripes.Fixed
open Center Slide Seven SquareTest Cubic

variable {m b i S n z d : ℕ} {p : Cubic} {l x Z W : ℤ}

theorem observation (late : 28 ≤ m) (side : b ≤ 1) (index : 2 ≤ i)
    (pay : 2^m ∣ n) (near : High (z:ℚ) ((m:ℤ)+4)) (room : 2^m ≤ z)
    (top : n+b ≤ 2^(2*m)) (old : 4 ≤ d) (seed : Frequency.Seed (n+b) (i+z) d) :
    High (observed b i n z) (4*(m:ℤ)) := by
  have odd : Odd (n+1) := by
    have dv : 2 ∣ n := dvd_trans (by simpa only [pow_one] using pow_dvd_pow 2 (by omega : 1 ≤ m)) pay
    obtain ⟨v,h⟩ := dv
    exact ⟨v,by omega⟩
  have inside := (Frequency.seed_small seed).1
  have log := (Nat.log_mono_right top).trans (Nat.log_pow (by decide) (2*m)).le
  have earlier := (Nat.log_mono_right inside).trans log
  have enough : 12*m < 2^m := by
    have step := square_pow (by omega : 4 ≤ m)
    nlinarith
  have value : High (shortMoment (n+b) (i+z) (6*m+i)) (↑(4*m:ℕ)) := by
    apply Slide.truncate (by omega) inside log (by omega)
    exact (Seeds.seed_precision old seed).of_le (by omega)
  rw [add_comm i z] at value
  have actual := (bottom_high near i).mul value
  have cmp := Seven.walk late pay odd near (by omega : 4*m ≤ 6*m+7)
    (by omega) (by omega) (by omega : 6*m+i ≤ n+1)
  rw [Seven.reserve,ite_eq_right (by omega : ¬i < 2)] at cmp
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl
  · have cross := Group3.transfer_long odd near (by omega : 6*m < z) (by omega : 6*m+i ≤ n)
    have one := ((nat_high n).add one_exact.high).mul actual
    have move := (Stripes.Left.gain_whole n z i).mul cmp
    convert ((cross.of_le (by omega : 4*(m:ℤ) ≤ ↑(6*m:ℕ))).sub
      (one.of_le (by omega))).add (move.of_le (by omega)) using 1
    simp only [observed,ite_true,Stripes.Left.gain,add_zero]
    ring
  convert (actual.of_le (by omega : 4*(m:ℤ) ≤ m+4+↑(4*m:ℕ))).sub (cmp.of_le (by omega)) using 1
  simp [observed]

def packet (b i S W : ℕ) := coefficients b i (2^i) S W

theorem packet_dvd {W l x : ℕ} (late : 28 ≤ m) (side : b ≤ 1) (index : 2 ≤ i)
    (pay : 2^m ∣ n) (near : High (z:ℚ) ((m:ℤ)+4)) (room : 2^m ≤ z)
    (top : n+b ≤ 2^(2*m)) (old : 4 ≤ d) (seed : Frequency.Seed (n+b) (i+z) d)
    (scale : l=2^(m-i)) (base : n=S*l*x+W*l^2) (line : z=2^i*l*x) :
    (l:ℤ)^4 ∣ (packet b i S W).val l x := by
  have high := observation late side index pay near room top old seed
  obtain ⟨r,eq⟩ := coefficient_read b i ((2:ℤ)^i) S W l x
  have atPoint : observed b i n z = (((packet b i S W).val l x:ℤ):ℚ) + (l:ℚ)^4*r := by
    rw [base,line,packet]
    push_cast at eq ⊢
    exact eq
  rw [atPoint] at high
  have ord : High (l:ℚ) ((m-i:ℕ):ℤ) := power_div (by rw [scale])
  have tail := (power_high ord 4).mul (integer_high r)
  have read := (high.of_le (by omega : (↑((m-i)*4:ℕ):ℤ) ≤ 4*m)).sub (tail.of_le (by omega))
  rw [add_sub_cancel_right,Moments.high_int] at read
  have pow : (l:ℤ)^4=2^((m-i)*4) := by rw [scale,Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
  rwa [pow]

def linear (p : Cubic) (x : ℤ) := p.a+p.b*x^2
def next (p : Cubic) (x : ℤ) := p.g+p.k*x^2
def cross (p : Cubic) := p.b*p.g-p.a*p.k
def value (p : Cubic) (l x : ℤ) := p.b*linear p x+cross p*l*x

theorem reduce_cost (h0 : p.const=0) (h1 : p.linear=0) (positive : 0<l)
    (cost : l^4 ∣ p.val l x) : l^2 ∣ linear p x+l*x*next p x := by
  have eq : p.val l x=l^2*(linear p x+l*x*next p x) := by
    unfold Cubic.val linear next
    rw [h0,h1]
    ring
  rw [eq,show l^4=l^2*l^2 by ring,mul_dvd_mul_iff_left (by positivity : l^2≠0)] at cost
  exact cost

theorem exact_quotient (cost : l^2 ∣ linear p x+l*x*next p x) : l^2 ∣ value p l x := by
  have div := dvd_trans (dvd_pow (dvd_refl l) (by decide : 2≠0)) cost
  rw [dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right l x) _)] at div
  have both := mul_dvd_mul (dvd_refl l) div
  rw [← sq] at both
  convert dvd_sub (dvd_mul_of_dvd_right cost p.b) (dvd_mul_of_dvd_right both (p.k*x)) using 1
  unfold value cross linear next
  ring

end Stripes.Fixed
