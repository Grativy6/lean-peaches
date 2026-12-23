import AfterHalf

noncomputable section
namespace Stripes.Continue
open Center Density Run Address Moments Window.K

variable {a n p k d b c e t v : ℕ}

/-- Two more digits of exclusion than RowTest. -/
def Early (a : ℕ) : Prop :=
    ∀ b < a, ¬ High (moment a b 1) ((a-bits a-4:ℕ):ℤ)

theorem below_trial (g : Shape a n p) (pass : Run.pass a p b k e c t v)
    (cheap : t ≤ a-bits a-4) (y : ℕ) (low : y < a) (same : y%2=b) :
    ¬ High (moment a y 1) ((a-bits a-4:ℕ):ℤ) := by
  simp only [Run.pass,decide_eq_true_eq,stage_eq,first,onDisk_coeff,Polynomial.taylor_coeff_zero,
    pow_zero,mul_one] at pass
  obtain ⟨fit,lt,rem,_,price,_,small,enough,tall,num,den⟩ := pass
  obtain ⟨m,ord⟩ := OrderTwo.exists_of_ne (show (base c).eval (a:ℤ)≠0 by
    intro z;exact den (by rw [z];simp))
  have le : m ≤ v := by
    by_contra! more
    exact den (dvd_trans (pow_dvd_pow _ more) ord.lower)
  have value := (high_int.mpr num).div (of_order ord)
  rw [← scaled _ _ _ small,mul_div_cancel_right₀ _ (of_order ord).ne] at value
  have near : High (moment a k 1) t := by
    have extra := short_change small fit enough tall
    simpa using extra.add (value.of_le (by omega : (t:ℤ) ≤ ((v+t:ℕ):ℤ)-m))
  intro high
  have compare := g.reflect (same.trans rem.symm) (e:=e)
  have h := compare.mp ((near.sub (high.of_le (by omega : (t:ℤ) ≤ ((a-bits a-4:ℕ):ℤ)))).of_le
    (by omega))
  rw [Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt (by omega : y<2^e)] at h
  omega

theorem cheaper : ∀ i j : Fin 17, 3 ≤ j.val → j.val < i.val →
    let a := address i.val j.val
    let pair := tableAt i.val j.val
    pair.1.t ≤ a-bits a-4 ∧ pair.2.t ≤ a-bits a-4 := by decide +kernel

theorem exclude_short (g : Shape a n p) : Early a := by
  by_cases large : 65536 ≤ a
  · have big : 16 ≤ bits a := Nat.le_log_of_pow_le (by decide) large
    have low := Nat.pow_log_le_self 2 (by omega : a≠0)
    intro b less paid
    have high := dvd_trans (pow_dvd_pow 2
      (by unfold request;omega : request a (bits a) ≤ a-bits a-4)) (room_value less paid)
    have := center_sixteen big low (below a) less high
    have := g.even
    omega
  have small : n ≤ 16 := g.depth_bound (by omega : a < 2^16)
  have high := g.length
  have bothOk := table_pass ⟨n,by omega⟩ ⟨p,by omega⟩ g.gap high
  have costs := cheaper ⟨n,by omega⟩ ⟨p,by omega⟩ g.gap high
  have eq : 2^n+2-2^p=a := by have := g.form;omega
  simp only [both,eq,Bool.and_eq_true,Trial.ok] at bothOk
  simp only [address,eq] at costs
  intro y low
  rcases (show y%2=0 ∨ y%2=1 by omega) with l|r
  · exact below_trial g bothOk.1 costs.1 y low l
  · exact below_trial g bothOk.2 costs.2 y low r

/-- On a transfer even d-3 input bits already reach the address.
    This gives four spare powers in the constant variation. -/
theorem Transfer.shorter (t : Transfer k a n p d) : a ≤ k%2^(d-3) := by
  let y := k%2^(d-3)
  by_contra! small
  have short : y < a := small
  obtain ⟨late,_,lvl,le,hit⟩ := t.terms
  have same : k%2^(d-3)=y%2^(d-3) := by simp [y]
  have move := (t.shape.reflect (parity_of_mod (by omega : 1 ≤ d-3) same)).mpr same
  have old : High (moment a y 1) (((d-3:ℕ):ℤ)+1-p) := by
    have h := (t.shape.width_eq k).1
    rw [t.price.2] at h
    simpa using move.add (hit.of_le (by omega))
  have carry := choose_change y (k-y) (d-3) a (Nat.dvd_sub_mod k)
  rw [Nat.sub_add_cancel (show y ≤ k from Nat.mod_le _ _),Nat.choose_eq_zero_of_lt short,
    Nat.sub_zero] at carry
  have lift : 2^(d-3-bits a) ∣ k.choose a := by
    by_cases l : d-3 ≤ bits a
    · simp [Nat.sub_eq_zero_of_le l]
    apply (Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos (bits a))).mp
    rw [← pow_add,Nat.add_sub_of_le (by omega : bits a ≤ d-3)]
    exact carry
  have lower := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.choose_pos le).ne').mp lift
  have A := t.shape.size.1
  have more : p*2+4 ≤ 2^p+2 := by
    have go (m : ℕ) (hi : 3 ≤ m) : m*2+4 ≤ 2^m+2 := by
      induction m,hi using Nat.le_induction with
      | base => decide
      | succ m high ih => rw [pow_succ];omega
    exact go p t.shape.gap
  have cost := t.price.1
  unfold Run.cost baseOrder at cost
  exact exclude_short t.shape y short (old.of_le (by omega))

end Stripes.Continue
