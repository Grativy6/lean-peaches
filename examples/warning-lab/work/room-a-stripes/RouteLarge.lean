import RouteQuotient
import RouteAmount

namespace Stripes.Group3

variable {p : Route} {l v j : ℤ} {m u : ℕ}

theorem bound_ordinary (ok : p.Valid) (large : (2:ℤ)^120 ≤ l^2) (live : 0 < l)
    (pos : 0 < v) (short : v*p.gap < p.w*l) (form : p.total l v=l^2*j) :
    0 < j ∧ j ≤ p.bound := by
  have a := ok.price.posA
  have b := ok.price.posB
  have c := ok.price.posC
  have gap : 0 < (p.gap:ℤ) := by have := ok.shape.limit;omega
  have limit : 0 < l^2*j := by rw [← form,Route.total];positivity
  have room : p.C*p.gap^2 < l^2 := ok.price.small.trans_le large
  have scale : p.A*p.w^2+p.B*p.w*p.gap+1 ≤ (p.bound+1)*(p.gap:ℤ)^2 := ok.price.cap
  have endAt : (p.gap:ℤ)^2*l^2*j < (p.gap:ℤ)^2*l^2*(p.bound+1) := by
    calc
      _ = p.A*(v*p.gap)^2+p.B*l*p.gap*(v*p.gap)+p.C*p.gap^2 := by
          rw [mul_assoc,← form,Route.total]
          ring
      _ ≤ p.A*(p.w*l)^2+p.B*l*p.gap*(p.w*l)+p.C*p.gap^2 := by gcongr
      _ = (p.A*p.w^2+p.B*p.w*p.gap)*l^2+p.C*p.gap^2 := by ring
      _ < (p.A*p.w^2+p.B*p.w*p.gap+1)*l^2 := by
          rw [add_mul _ 1,one_mul]
          exact add_lt_add_right room _
      _ ≤ ((p.bound+1)*(p.gap:ℤ)^2)*l^2 := mul_le_mul_of_nonneg_right scale (by positivity)
      _ = _ := by ring
  exact ⟨pos_of_mul_pos_right limit (by positivity),
    Int.lt_add_one_iff.mp (lt_of_mul_lt_mul_left endAt (by positivity))⟩

theorem large_impossible (ok : p.Valid) (late : 80 ≤ m) (pos : 0 < u)
    (short : u*p.gap < p.w*length m)
    (hit : (length m:ℤ)^2*2^(p.precision m) ∣ p.amount (length m) u) : False := by
  rw [Route.precision,ite_eq_left late] at hit
  have power : (length m:ℤ)=2^(m-3) := by rw [length,Nat.cast_pow,Nat.cast_ofNat]
  have depth := ok.shape.depth
  obtain ⟨j,eq,price⟩ := forced ok.price power (by omega) (by omega) hit
  have big : (2:ℤ)^120 ≤ (length m:ℤ)^2 := by
    rw [power,← pow_mul]
    exact pow_le_pow_right₀ (by decide) (by omega)
  have live : (0:ℤ)<length m := by rw [power];positivity
  obtain ⟨lo,hi⟩ := bound_ordinary ok big live (by exact_mod_cast pos : (0:ℤ)<u)
    (by exact_mod_cast short) eq
  have min := ok.price.posR
  have max := ok.price.ltR
  have excludes := ok.price.excludes
  rw [Int.ModEq,Int.emod_eq_of_lt lo.le (by omega),Int.emod_eq_of_lt min.le max] at price
  omega

end Stripes.Group3
