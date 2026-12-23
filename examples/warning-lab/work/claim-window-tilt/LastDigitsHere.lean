import TurnResults
namespace Window.Turn
open Window.K Window.Warning

-- Only the two middle quarter-positions are possible. The proof
-- compares integer squares and handles both strict endpoints.
theorem middle_quarters {x F A B D N : ℤ} {z : ℕ}
    (xp : 0<x) (dp : 0<D) (ab : 0<B) (le : B≤A)
    (room : D*A<3*x) (beyond : x<D*B) (enough : 3≤D)
    (fp : 0<x*F-A) (lo : (x*F-A)^2<x^2*N) (hi : x^2*N<(x*F-B)^2)
    (left : (z:ℤ)^2≤N*D^2) (right : N*D^2<((z:ℤ)+1)^2) :
    (z:ℤ)+3=D*F ∨ (z:ℤ)+2=D*F := by
  have yp : 1≤F := by
    have := pos_of_mul_pos_right (by omega : 0<x*F) xp.le
    omega
  have low : 0≤D*F-3 := by have := le_mul_of_one_le_right dp.le yp;omega
  have between : x*(D*F-3) < D*(x*F-A) := by linarith only [room]
  have a : (D*F-3)^2<N*D^2 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg x)
    calc
      _ = (x*(D*F-3))^2 := by ring
      _ < (D*(x*F-A))^2 := pow_lt_pow_left₀ between (mul_nonneg xp.le low) (by decide)
      _ = D^2*(x*F-A)^2 := by ring
      _ < D^2*(x^2*N) := mul_lt_mul_of_pos_left lo (by positivity)
      _ = _ := by ring
  have b : N*D^2<(D*F-1)^2 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg x)
    have less : D*(x*F-B) < x*(D*F-1) := by linarith only [beyond]
    calc
      _ = D^2*(x^2*N) := by ring
      _ < D^2*(x*F-B)^2 := mul_lt_mul_of_pos_left hi (by positivity)
      _ = (D*(x*F-B))^2 := by ring
      _ < (x*(D*F-1))^2 := pow_lt_pow_left₀ less (mul_nonneg dp.le (by omega)) (by decide)
      _ = _ := by ring
  have one := (pow_lt_pow_iff_left₀ low (by positivity) (by decide : 2≠0)).mp (a.trans right)
  have two' := (pow_lt_pow_iff_left₀ (by positivity) (by omega : 0≤D*F-1)
    (by decide : 2≠0)).mp (left.trans_lt b)
  omega

def length (n : ℕ) := n.log2-40

theorem runway {n : ℕ} (h : Later n) :
    33554392≤length n ∧
    (2:ℤ)^(length n+2)*1483659018241 < 3*shift 16 n ∧
    shift 16 n < (2:ℤ)^(length n+2)*1483659018240 := by
  have q := all_later h
  rw [depth_paid.2.1] at q
  have bound : 33554392≤length n := by unfold length;omega
  have eq : n.log2=length n+40 := by unfold length;omega
  have p : 0<n := by have := (power_iff _ _).mp h.1;omega
  have lo : (2:ℤ)^n.log2≤n := by exact_mod_cast Nat.log2_self_le p.ne'
  have hi : (n:ℤ)<(2:ℤ)^(n.log2+1) := by exact_mod_cast Nat.lt_log2_self
  rw [eq,pow_add] at lo
  rw [eq,pow_succ,pow_add] at hi
  rw [pow_add,shift]
  have non : (0:ℤ)<2^length n := by positivity
  exact ⟨bound,by norm_num at lo ⊢;omega,by norm_num at hi ⊢;omega⟩

theorem last_two {n b : ℕ} (h : Later n) (p : ways n 16=2^b) :
    let z := (root b (length n+2):ℤ)
    let y := (2:ℤ)^(length n+2)*value (shift 16 n) eighth
    z+3=y ∨ z+2=y := by
  obtain ⟨_,lo,hi⟩ := runway h
  have big := (beyond h.1 h.2).2
  let x := shift 16 n
  let t := length n+2
  let z := root b t
  let N := base*2^b
  have fact : poly 16 x = (N:ℤ) := by
    rw [show x=shift 16 n by rfl,at_center,p,norm]
    unfold N base
    push_cast
    rfl
  have d := from2 big
  change Inside 16 2 1 eighth (-1483659018241) (-1483659018240) x at d
  rw [Inside,pow_one,one_mul,←sub_eq_add_neg,←sub_eq_add_neg,fact] at d
  have l : z^2 ≤ N*(2^t)^2 := by rw [sq z];exact Nat.sqrt_le _
  have u : N*(2^t)^2 < (z+1)^2 := by rw [sq (z+1)];exact Nat.lt_succ_sqrt _
  have pos : 0<x := by unfold x shift;unfold bigStart at big;omega
  have paid : 3≤(2:ℤ)^t := le_trans (by decide : (3:ℤ)≤2^2)
    (pow_le_pow_right₀ (by decide) (by unfold t;omega))
  apply middle_quarters (N:=(N:ℤ)) pos (by omega : 0<(2:ℤ)^t) (by decide)
    (by decide) lo hi paid d.1 d.2.1 d.2.2
  · exact_mod_cast l
  · exact_mod_cast u

end Window.Turn
