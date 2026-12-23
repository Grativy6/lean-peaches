import ExactOne
import Direction

namespace Window.Growing
open Window.K Window.Warning Window.Meters Window.Turn

-- Include exact hits so that a failed high test excludes those as well.
structure Front (k L n b : ℕ) : Prop where
  beyond : k<n
  within : L≤b
  reaches : 2^b≤ways n k
  gap : ways n k<2^b+2^(b-L)

def beginAt (k g : ℕ) := Nat.clog 2
  (max (threshold k).natAbs (4*2^g*(cost k).natAbs))

def askHigh (k g b : ℕ) := b/k+k.log2+g+7

variable {k m n d L b g : ℕ}

theorem echo_front (e : Echo k m L n b) : Front k L n b := by
  obtain ⟨gt,le,t,_,top,_,_⟩ := e
  have u := (inside le t).mp top
  exact ⟨gt,le,t.le,by omega⟩

theorem hit_front (h : k<n) (eq : ways n k=2^b) (l : L≤b) : Front k L n b :=
  ⟨h,l,eq.ge,by rw [eq];have := Nat.two_pow_pos (b-L);omega⟩

theorem lower_shift (hk : 0<k) (e : Front k L n b) :
    (2:ℤ)^(b/k) ≤ shift k n := by
  have h := e.reaches.trans (Window.Growing.upper n k)
  have a : (2^(b/k))^k≤(n+1)^k := by
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self b k)).trans h
  have t := (Nat.pow_le_pow_iff_left hk.ne').mp a
  have gt := e.beyond
  have w : (2:ℤ)^(b/k) ≤ (n:ℤ)+1 := by exact_mod_cast t
  unfold shift
  omega

theorem large_shift (hk : 0<k) (e : Front k L n b) (wide : beginAt k g≤b/k) :
    threshold k≤shift k n ∧ 4*(2:ℤ)^g*cost k≤shift k n := by
  have a := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mp wide
  obtain ⟨l,r⟩ := max_le_iff.mp a
  have low := lower_shift hk e
  have c : (4:ℤ)*2^g*(cost k).natAbs≤2^(b/k) := by exact_mod_cast r
  constructor
  · have bnd : ((threshold k).natAbs:ℤ) ≤ 2^(b/k) := by exact_mod_cast l
    exact Int.le_natAbs.trans (bnd.trans low)
  · exact (mul_le_mul_of_nonneg_left Int.le_natAbs (by positivity : 0≤4*(2:ℤ)^g)).trans
      (c.trans low)

theorem large_count (k : ℕ) : norm k≤(2:ℤ)^(k*(k.log2+2)) := by
  rw [Window.Turn.norm,show k*(k.log2+2)=k+(k.log2+1)*k by ring,pow_add,pow_mul]
  have h := (Nat.factorial_le_pow k).trans
    (Nat.pow_le_pow_left (Nat.lt_log2_self (n:=k)).le k)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)

theorem upper_shift (hk : 2≤k) (e : Front k L n b) (hx : threshold k≤shift k n) :
    shift k n ≤ (2:ℤ)^(b/k+k.log2+4) := by
  let x := shift k n
  have lo : 1<x := (high hk hx).2.2
  have ub : (ways n k:ℤ)<2^(b+1) := by
    have a := Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le b L)
    have w := e.gap
    have p : ways n k<2^(b+1) := by rw [pow_succ];omega
    exact_mod_cast p
  have poly_upper : poly k x < (2:ℤ)^(k*(k.log2+2)+(b+1)) := by
    rw [pow_add,show x=shift k n by rfl,at_center]
    exact (mul_lt_mul_of_pos_left ub (norm_pos k)).trans_le
      (mul_le_mul_of_nonneg_right (large_count k) (by positivity))
  have room : k*(k.log2+2)+(b+1)≤(b/k+k.log2+3)*k := by
    have r := Nat.mod_lt b (by omega : 0<k)
    have a := Nat.mod_add_div b k
    nlinarith
  have key : (x-1)^k<((2:ℤ)^(b/k+k.log2+3))^k := by
    rw [←pow_mul]
    exact (nearest hk hx).1.trans (poly_upper.trans_le
      (pow_le_pow_right₀ (by norm_num) room))
  have result := (pow_lt_pow_iff_left₀ (by omega : 0≤x-1) (by positivity)
    (by omega : k≠0)).mp key
  change x≤(2:ℤ)^(b/k+k.log2+3+1)
  rw [pow_succ]
  omega

end Window.Growing
