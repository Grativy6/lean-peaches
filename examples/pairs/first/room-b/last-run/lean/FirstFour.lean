import BinaryLength
/- The leading end of the same row. One leading digit is always 1.
   Number the positions AFTER it starting at 1. -/
namespace Lead
open Window.K Window.Warning Window.Turn
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1024

def prefixes := [7130806,7446514,7776199,8120481,4240002,4427723,4623755,4828466,5042241,5265480,5498603,5742047,5996269,6261746,6538978,6828483]
def high (j : ℕ) : ℕ := prefixes[j]?.getD 0
def lift (j : ℕ) := (j+44)/16
def scaled (j : ℕ) := (16:ℕ).factorial * 2^(j+16*(54-lift j))

theorem table : ∀ i : Fin 16, let j := i.val; let x := high j
    2^22≤x ∧ x<2^23 ∧ (x*2^32)^16 ≤ scaled j ∧ scaled j < ((x+1)*2^32-16)^16 :=
  by decide +kernel

def head (n : ℕ) : ℕ := n / 2^(n.log2-22)
def taps (x : ℕ) := 8*(x/2^18%2) + 4*(x/2^14%2) + 2*(x/2^12%2) + x%2
def read (n : ℕ) := (n.log2%3,taps (head n))
def label (r : ℕ) := (lift r%3,taps (high (r%16)))
def old (r : ℕ) := r≤16 ∨ r=32

theorem identify {i j : ℕ} (p : old i) (q : old j) (same : label i=label j) : i=j := by
  have direct : ∀ x y : Fin 33,
      (x.val≤16 ∨ x.val=32) → (y.val≤16 ∨ y.val=32) →
        label x.val=label y.val → x.val=y.val := by decide +kernel
  unfold old at p q
  exact direct ⟨i,by omega⟩ ⟨j,by omega⟩ p q same

theorem bracket {n b : ℕ} (hit : Extra n 16) (late : n≠33) (count : ways n 16 = 2^b) :
    864≤b ∧ (n-16)^16 ≤ (16:ℕ).factorial * 2^b ∧ (16:ℕ).factorial * 2^b < n^16 := by
  have pos : 16<n := (power_iff _ _).mp hit |>.1
  obtain ⟨lo,hi⟩ := power_window hit late
  have big := (beyond hit late).2
  have full := lower_power (u:=60)
    (le_trans (Nat.pow_le_pow_right (by decide) (by decide : 60≤8192)) (sixteen_next n hit late).2.2.2.1) big
  rw [at_center,count,Nat.cast_pow,Nat.cast_ofNat] at lo hi
  have low := full.trans lo
  have limit : Window.Turn.norm 16 < (2:ℤ)^61 := by decide +kernel
  have ds := low.trans (mul_lt_mul_of_pos_right limit (by positivity))
  rw [←pow_add] at ds
  have e := (pow_lt_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp ds
  have l : (2*((n-16:ℕ):ℤ))^16 ≤ Window.Turn.norm 16*2^b :=
    (pow_le_pow_left₀ (by positivity) (by unfold shift;omega) _).trans lo.le
  have u : Window.Turn.norm 16*2^b < (2*(n:ℤ))^16 :=
    hi.trans_le (pow_le_pow_left₀ (by unfold shift;omega) (by unfold shift;omega) _)
  unfold Window.Turn.norm at l u
  rw [mul_pow,mul_assoc] at l
  rw [mul_pow,mul_assoc] at u
  refine ⟨by omega,?_,?_⟩
  · exact_mod_cast le_of_mul_le_mul_left l (by positivity : (0:ℤ)<2^16)
  · exact_mod_cast lt_of_mul_lt_mul_left u (by positivity : (0:ℤ)≤2^16)

theorem locate {n b : ℕ} (large : 864≤b)
    (lo : (n-16)^16 ≤ (16:ℕ).factorial * 2^b) (hi : (16:ℕ).factorial * 2^b < n^16) :
    n.log2=lift b ∧ head n=high (b%16) := by
  let j := b%16
  let u := lift b - 54
  let p := high j
  have small : j<16 := by unfold j;omega
  obtain ⟨p0,p1,c0,c1⟩ := table ⟨j,small⟩
  change 2^22 ≤ p at p0
  change p < 2^23 at p1
  change (p*2^32)^16 ≤ scaled j at c0
  change scaled j < ((p+1)*2^32-16)^16 at c1
  have basic : j+16*(54-lift j)+u*16=b := by unfold u j lift;omega
  have scale : scaled j*(2^u)^16= (16:ℕ).factorial*2^b := by
    unfold scaled
    rw [mul_assoc,←pow_mul,←pow_add,basic]
  have z : u+32=lift b-22 ∧ u+54=lift b := by unfold u lift;omega
  have low : p*2^32*2^u<n := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 16≠0)).mp
    rw [mul_pow _ (2^u)]
    exact ((Nat.mul_le_mul_right _ c0).trans_eq scale).trans_lt hi
  have up : n-16 < ((p+1)*2^32-16)*2^u := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 16≠0)).mp
    rw [mul_pow _ (2^u)]
    exact (lo.trans_eq scale.symm).trans_lt (Nat.mul_lt_mul_of_pos_right c1 (by positivity))
  rw [Nat.sub_mul] at up
  have pow := Nat.two_pow_pos u
  have top : n<(p+1)*2^32*2^u := by omega
  have len : n.log2=lift b := by
    apply (Nat.log2_eq_iff (by omega : n≠0)).mpr
    constructor
    · have small0 := (Nat.mul_le_mul_right (2^u) (Nat.mul_le_mul_right (2^32) p0)).trans low.le
      rwa [←pow_add,←pow_add,show 22+32+u=lift b by omega] at small0
    · have big0 := top.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (2^32) p1))
      rwa [←pow_add,←pow_add,show 23+32+u=lift b+1 by omega] at big0
  refine ⟨len,?_⟩
  unfold head
  rw [len,←z.1,Nat.add_comm u 32,pow_add]
  apply Nat.div_eq_of_lt_le
  · rw [←mul_assoc];exact low.le
  · rw [←mul_assoc];exact top

theorem read_label {n b : ℕ} (hit : Extra n 16) (late : n≠33) (power : ways n 16=2^b) :
    read n=label b := by
  obtain ⟨large,lo,hi⟩ := bracket hit late power
  obtain ⟨len,bits⟩ := locate large lo hi
  rw [read,len,bits];rfl

theorem project {m b : ℕ} (room : 48∣m) : label b=label (b%m) := by
  have e := Nat.mod_mod_of_dvd b room
  unfold label lift;congr 1
  · omega
  · rw [Nat.mod_mod_of_dvd b (dvd_trans (by decide : 16∣48) room)]

end Lead
