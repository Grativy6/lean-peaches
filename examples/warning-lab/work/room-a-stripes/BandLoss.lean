import BandCharge
import BandLink

noncomputable section
namespace Stripes.Binary
open Center Slide SquareTest Seven Expansion

variable {m i u w b x y d n : ℕ} {D : Finset ℕ}

theorem original_square (test : Reads m y) : 2^(m-5) ∣ squareForm y := by
  have two : Exact (2:ℚ) 1 := by simpa using exact_two 1
  have high : High (2*(squareForm y:ℚ)) ((↑(m-5:ℕ):ℤ)+1) := by
    by_cases short : m ≤ 4
    · rw [show m-5=0 by omega]
      simpa using two.high.mul (nat_high (squareForm y))
    unfold Reads at test
    rw [first_value] at test
    convert ((nat_high 45045).mul test.neg).of_le
      (by omega : (↑(m-5:ℕ):ℤ)+1 ≤ 0+↑(m-4:ℕ)) using 1
    unfold squareForm
    push_cast
    ring
  have score : High ((↑(squareForm y:ℕ):ℤ):ℚ) (↑(m-5:ℕ)) := by
    rw [Int.cast_natCast]
    exact ((Moments.mul_scale two).mp high).of_le (by omega)
  exact_mod_cast Moments.high_int.mp score

theorem base_offset (ok : Witness b m (right 1 3 m y) i w u) :
    (2:ℤ)^(m-i.log2) ∣ (u:ℤ)-y := by
  have low := ok.large
  have h := offset_bits ok.form
  rw [max_eq_right (by omega : 3 ≤ i.log2)] at h
  apply Moments.high_int.mp
  simpa using h

theorem add_bit (deep : 1 ≤ d) (dvd : (2:ℤ)^d ∣ (u:ℤ)-y) :
    (2:ℤ)^(d+1) ∣ (squareForm u:ℤ)-squareForm y := by
  have even : (2:ℤ) ∣ (u:ℤ)-y := dvd_trans
    (by simpa only [pow_one] using pow_dvd_pow (2:ℤ) deep) dvd
  have add : (2:ℤ) ∣ (u:ℤ)+y := by omega
  rw [pow_succ]
  convert dvd_mul_of_dvd_right (mul_dvd_mul dvd add) (16368508691:ℤ) using 1
  unfold squareForm
  push_cast
  ring

theorem root_offset (late : 28 ≤ m) (mir : Mirror m y)
    (ok : Witness b m (right 1 3 m y) i w u) (six : 6 ≤ i.log2) :
    2^(m-i.log2+1) ∣ squareForm u := by
  have p := (covers late).2
  have lim := ok.limit
  have old : (2:ℤ)^(m-5) ∣ (squareForm y:ℤ) := by exact_mod_cast original_square mir.test
  have lower := dvd_trans (pow_dvd_pow (2:ℤ) (by omega : m-i.log2+1 ≤ m-5)) old
  have adjust := add_bit (by omega) (base_offset ok)
  exact_mod_cast (dvd_sub_left lower).mp adjust

def Miss (m : ℕ) := ∃ y, Mirror m y ∧ ¬Full m (right 1 3 m y)

theorem genuine (late : 28 ≤ m) (mir : Mirror m y) (loss : ¬Full m (right 1 3 m y)) :
    ∃ b i w u, b ≤ 1 ∧ Witness b m (right 1 3 m y) i w u ∧
      6 ≤ i.log2 ∧ u < 2^bandLo m ∧ 2^(m-i.log2+1) ∣ squareForm u ∧
      2^i*u < 2^(m+i.log2) ∧ m ≤ 3*i+4*i.log2+17 := by
  have fit := mirror_fit late mir.top
  obtain ⟨b,side,bad⟩ : ∃ b ≤ 1,
      (Window.Roots.places (row b m (right 1 3 m y))).card ≠ row b m (right 1 3 m y) := by
    by_contra! none
    exact loss ⟨by simpa [row] using none 0 (by decide),
      by simpa [row,add_comm] using none 1 (by decide)⟩
  obtain ⟨a,i,j,u,_,tr,big,_⟩ := Group3.from_sixteen late side fit bad
  obtain ⟨w,ok⟩ := get fit tr big
  have six := at_least_six tr ok mir
  have high := (Nat.pow_le_pow_right (by decide : 0<2) six).trans ok.low
  refine ⟨b,i,w,u,side,ok,six,charge_offset tr ok six mir,root_offset late mir ok six,
    ?_,narrow_height ok high side mir.test⟩
  have step := tr.size.trans_le (Nat.mul_le_mul ((size_zero_one side).trans ok.hi) fit)
  rwa [← pow_add,show i.log2+1+(m-1)=m+i.log2 by omega] at step

theorem narrow_window (late : 28 ≤ m) (lost : Miss m) :
    64 ≤ m ∧ ∃ u, 0 < u ∧ u < 2^bandLo m ∧ 2^(bandHi m+1) ∣ squareForm u := by
  obtain ⟨y,mir,loss⟩ := lost
  obtain ⟨b,i,w,u,_,ok,six,small,dvd,_⟩ := genuine late mir loss
  have cap := ok.limit
  refine ⟨(Nat.le_log2 (by omega : m ≠ 0)).mp (show 6 ≤ m.log2 by omega),
    u,ok.positive,small,dvd_trans (pow_dvd_pow _ ?_) dvd⟩
  unfold bandHi
  omega

theorem full_mixed (late : 28 ≤ m) (mir : Mirror m y)
    (deep : 1 ≤ d) (root : 2^d ∣ squareForm x) (room : ∀ j ∈ D, j+2 ≤ d)
    (seen : 64 ≤ m → mixed x m D) : Full m (right 1 3 m y) := by
  by_contra loss
  obtain ⟨high,u,pos,small,paid⟩ := narrow_window late ⟨y,mir,loss⟩
  exact no_small_square deep root room (seen high) pos small paid

theorem certified_route {limit : ℕ} {steps : List (ℕ × ℕ)}
    (square : correctAt x d) (depth : 1 ≤ d)
    (routeOK : plan x d limit 64 steps = true)
    (late : 28 ≤ m) (cap : m ≤ limit) (mir : Mirror m y) :
    Full m (right 1 3 m y) :=
  full_mixed (x:=x) (D:=slots steps) (d:=d) late mir
    depth (Nat.dvd_iff_mod_eq_zero.mpr square)
    (fun _ mem => plan_depth routeOK mem) (fun lo => plan_sound routeOK lo cap)

theorem through_twelve_million (late : 28 ≤ m) (cap : m ≤ 12000000)
    (mir : Mirror m y) : Full m (right 1 3 m y) :=
  certified_route checked_route.1 (by decide) checked_route.2 late cap mir

theorem both_full (late : 28 ≤ m) (cap : m ≤ 12000000) :
    ∃ y z, Mirror m y ∧ Mirror m z ∧ y+z=3*2^(m-6) ∧ y ≠ z ∧
      Full m (right 1 3 m y) ∧ Full m (right 1 3 m z) := by
  obtain ⟨y,z,left,rightPart,eq,ne⟩ := pair_exists late
  exact ⟨y,z,left,rightPart,eq,ne,through_twelve_million late cap left,
    through_twelve_million late cap rightPart⟩

end Stripes.Binary
