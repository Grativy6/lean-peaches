import RunFamily

noncomputable section
namespace Stripes.Locator
open Center Run Finset Moments

variable {a n p i k t : ℕ}

def offset (p : ℕ) : ℚ := 2-2^p
def value (p k : ℕ) : ℚ := ∑ i ∈ range (k+1), (w k i:ℚ)/(offset p-i)

theorem translate (g : Shape a n p) : (a:ℚ)=offset p+2^n := by
  have eq := congrArg (Nat.cast : ℕ → ℚ) g.form
  push_cast at eq
  rw [offset]
  linear_combination eq

theorem subtract_shift (g : Shape a n p) (old : Exact ((a:ℚ)-i) t) (early : t < n) :
    Exact (offset p-i) t := by
  have charge : Exact ((2:ℚ)^n) n := by simpa using pow_cost n 1
  have moved := old.add (charge.high.neg.of_le (by omega))
  rw [translate g] at moved
  convert moved using 1
  ring

theorem negative_price (gap : 3 ≤ p) (pos : 0 < i) (diff : i ≠ 2) :
    ∃ t : ℕ, t ≤ Nat.log 2 i+1 ∧ Exact (offset p-i) t := by
  let n := p+i+2
  let a := address n p
  have g : Shape a n p := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (by unfold n;omega : p ≤ n)
    exact ⟨gap,by unfold n;omega,by unfold a address;omega⟩
  have large : i < a := by
    have := Nat.lt_two_pow_self (n:=p+i)
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : p ≤ p+i)
    have eq : 2^n=2^(p+i)*4 := by rw [show n=p+i+2 from rfl,pow_add];rfl
    have := g.form
    omega
  obtain ⟨t,le,ord⟩ := g.difference pos diff large.ne
  have low := Nat.log_le_self 2 i
  exact ⟨t,le,subtract_shift g ord (by unfold n;omega)⟩

theorem regular_bound (g : Shape a n p) (le : i ≤ k) (out : i ≠ a) (diff : i≠2) :
    High ((w k i:ℚ)/((offset p-i)*((a:ℚ)-i))) (-2) := by
  by_cases z : i=0
  · subst i
    have old : Exact ((a:ℚ)-(0:ℕ)) ((1:ℕ):ℤ) := by simpa using g.zero
    have next := subtract_shift g old (by have := g.gap;have := g.length;omega)
    exact ((weight le).div (next.mul old)).high.of_le (by omega)
  obtain ⟨u,lt,old⟩ := g.difference (by omega) diff out
  obtain ⟨v,le',fresh⟩ := negative_price g.gap (by omega) diff
  have := Lift.log_bound (by omega : 0 < i)
  exact ((weight le).div (fresh.mul old)).high.of_le (by omega)

theorem difference_eq (g : Shape a n p) (out : i ≠ a) (k : ℕ) :
    (w k i:ℚ)/(offset p-i)-(w k i:ℚ)/((a:ℚ)-i) =
      2^n*((w k i:ℚ)/((offset p-i)*((a:ℚ)-i))) := by
  have ne : (a:ℚ)-i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast out.symm)
  have neg : offset p-i ≠ 0 := by
    have low := Nat.pow_le_pow_right (by decide : 0<2) g.gap
    have high : (8:ℚ) ≤ 2^p := by exact_mod_cast low
    unfold offset
    linarith [(show (0:ℚ) ≤ i by positivity)]
  field_simp
  rw [translate g]
  ring

theorem regular_change (g : Shape a n p) (le : i ≤ k) (out : i ≠ a) (diff : i≠2) :
    High ((w k i:ℚ)/(offset p-i)-(w k i:ℚ)/((a:ℚ)-i)) ((n:ℤ)-2) := by
  rw [difference_eq g out]
  have shift : Exact ((2:ℚ)^n) n := by simpa using pow_cost n 1
  exact shift.high.mul (regular_bound g le out diff)

theorem special_change (g : Shape a n p) (size : Exact (w k 2:ℚ) ((p:ℤ)-1)) :
    Exact ((w k 2:ℚ)/(offset p-(2:ℕ))-(w k 2:ℚ)/((a:ℚ)-(2:ℕ))) ((n:ℤ)-p-1) := by
  rw [difference_eq g (by have := g.size;omega : 2 ≠ a)]
  have top : Exact ((a:ℚ)-(2:ℕ)) p := by simpa using g.two
  have bot := subtract_shift g top g.length
  have shift : Exact ((2:ℚ)^n) n := by simpa using pow_cost n 1
  exact (by convert shift.mul (size.div (bot.mul top)) using 1; omega)

theorem missing_term (g : Shape a n p) (le : a ≤ k) :
    High ((w k a:ℚ)/(offset p-a)) ((n:ℤ)-2) := by
  have shift : Exact ((2:ℚ)^n) n := by simpa using pow_cost n 1
  have price : Exact (offset p-a) n := by
    rw [translate g,sub_add_cancel_left]
    exact ⟨neg_ne_zero.mpr shift.ne,by rw [padicValRat.neg,shift.eq]⟩
  have bound : 2*(n-1) ≤ 2^(n-1) := Nat.mul_le_pow (by decide) _
  have cut := Nat.pow_le_pow_right (by decide : 0<2) (by have := g.length;omega : p ≤ n-1)
  have power : 2^n=2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by have := g.length;omega)]
  have := g.form
  exact ((weight le).div price).high.of_le (by omega)

end Stripes.Locator
