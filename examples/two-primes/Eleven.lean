import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Compare a fixed raw x-coordinate with the table in the aligned
coordinate u=x/d, on y^2=x^3-d^2*x for d=1,5. Integers cover every
residue. The count agrees with an actual finite set of square roots. -/
namespace PrimeWorkshop.Eleven
open legendreSym
variable (p : ℕ) [Fact p.Prime]

def rhs (d x : ℤ) := x^3 - d^2*x
noncomputable def count (d x : ℤ) : ℤ := legendreSym p (rhs d x) + 1

theorem as_roots (hp : p ≠ 2) (d x : ℤ) :
    count p d x = (({y : ZMod p | y^2 = (rhs d x : ZMod p)}.toFinset.card : ℕ) : ℤ) :=
  (card_sqrts p hp _).symm

theorem nonzero {a : ℕ} (ha : ¬ p ∣ a) : legendreSym p a ≠ 0 := by
  rw [Ne,eq_zero_iff,Int.cast_natCast,ZMod.natCast_eq_zero_iff]
  exact ha

theorem small {a : ℕ} (ha : 0 < a) (lt : a < p) :
    legendreSym p a ≠ 0 := nonzero p (Nat.not_dvd_of_pos_of_lt ha lt)

theorem square_two (hp : 7 ≤ p) : legendreSym p (2^2) = 1 := by
  apply legendreSym.sq_one'
  apply mt (legendreSym.eq_zero_iff p _).mpr
  exact small p (a:=2) (by decide) (by omega)

theorem at_eleven (hp : 7 ≤ p) :
    count p 1 11 = legendreSym p 5 * legendreSym p 66 + 1 ∧
    count p 5 11 = legendreSym p 66 + 1 := by
  unfold count
  rw [show rhs 1 11 = 2^2*(5*66) by decide, show rhs 5 11 = 2^2*(2^2*66) by decide]
  simp only [legendreSym.mul,square_two p hp, one_mul, and_self]

theorem at_five (hp : 7 ≤ p) :
    legendreSym p 5 = 1 ↔ p % 5 = 1 ∨ p % 5 = 4 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have qr := legendreSym.quadratic_reciprocity_one_mod_four
    (p:=5) (q:=p) (by decide) (by omega)
  rw [show (5 : ℤ) = ↑(5:ℕ) from rfl,qr,legendreSym.mod,← Int.natCast_emod]
  have h : p%5<5 := by omega
  interval_cases p%5 <;> norm_num

theorem fixed_raw (hp : 7 ≤ p) :
    count p 1 11 = count p 5 11 ↔ legendreSym p 5 = 1 := by
  obtain ⟨a,b⟩ := at_eleven p hp
  rw [a,b,add_left_inj]
  constructor
  · intro h
    by_cases zero : legendreSym p 66 = 0
    · have div : p ∣ 66 := by
        by_contra notdiv
        exact (nonzero p notdiv) zero
      have prim : Nat.Prime p := Fact.out
      rw [show 66=6*11 by decide] at div
      have dvd := (prim.dvd_mul.mp div).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
      have eq := ((show Nat.Prime 11 by decide).eq_one_or_self_of_dvd p dvd).resolve_left (by omega)
      exact (at_five p hp).mpr (by omega)
    · exact mul_right_cancel₀ zero (h.trans (one_mul _).symm)
  · intro h; rw [h,one_mul]

theorem aligned (hp : 7 ≤ p) (u : ℤ) :
    count p 5 (5*u) - 1 = legendreSym p 5 * (count p 1 u - 1) := by
  have nz : legendreSym p 5 ≠ 0 := small p (a:=5) (by decide) (by omega)
  have sq : legendreSym p (5^2) = 1 :=
    legendreSym.sq_one' p (mt (legendreSym.eq_zero_iff p _).mpr nz)
  have step : rhs 5 (5*u) = 5^2*(5*rhs 1 u) := by unfold rhs; ring
  simp only [count,step,legendreSym.mul,sq,one_mul,add_sub_cancel_right]

theorem one_mark (hp : 7 ≤ p) :
    count p 1 11 = count p 5 11 ↔ ∀ u : ℤ, count p 1 u = count p 5 (5*u) := by
  rw [fixed_raw p hp]
  constructor
  · intro h u
    have same := aligned p hp u
    rw [h,one_mul] at same
    omega
  · intro h
    have same := aligned p hp 2
    rw [← h] at same
    have nz : count p 1 2 - 1 ≠ 0 := by
      simp only [count,add_sub_cancel_right]
      rw [show rhs 1 2=6 by decide]
      exact small p (a:=6) (by decide) (by omega)
    exact mul_right_cancel₀ nz (same.symm.trans (one_mul _).symm)

def Faithful (x : ℤ) : Prop :=
  ∀ q : ℕ, ∀ [Fact q.Prime], 7 ≤ q →
    (count q 1 x = count q 5 x ↔ ∀ u : ℤ, count q 1 u = count q 5 (5*u))

theorem works : Faithful 11 := by
  intro q _ hq
  exact one_mark q hq

theorem smallest {x : ℤ} (ok : Faithful x) (pos : 0 ≤ x) : 11 ≤ x := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have : Fact (Nat.Prime 31) := ⟨by decide⟩
  have left := ok 17 (by decide)
  have right := ok 31 (by decide)
  rw [←one_mark 17 (by decide),fixed_raw 17 (by decide),at_five 17 (by decide)] at left
  rw [←one_mark 31 (by decide),fixed_raw 31 (by decide),at_five 31 (by decide)] at right
  by_contra! low
  interval_cases x <;> norm_num [count,rhs] at left <;> norm_num [count,rhs] at right


/-- The nonempty flag is enough even when the two equal counts are one. -/
theorem one_bit (hp : 7 ≤ p) :
    ((count p 1 11 ≠ 0) ↔ (count p 5 11 ≠ 0)) ↔
      ∀ u : ℤ, count p 1 u = count p 5 (5*u) := by
  rw [← one_mark p hp]
  constructor
  · intro bit
    obtain ⟨a,b⟩ := at_eleven p hp
    have nz : legendreSym p 5 ≠ 0 := small p (a:=5) (by decide) (by omega)
    have dich (z : ℤ) (h : legendreSym p z ≠ 0) :
        legendreSym p z = 1 ∨ legendreSym p z = -1 :=
      eq_one_or_neg_one p (mt (legendreSym.eq_zero_iff p _).mpr h)
    by_cases h : legendreSym p 66 = 0
    · simp [a,b,h]
    rcases dich 5 nz with hf|hf <;> rcases dich 66 h with hs|hs <;>
      simp [a,b,hf,hs] at bit ⊢
  · intro same; rw [same]

/-- Even a fixed recoding of the raw count, into any alphabet, cannot
make a smaller nonnegative position an exact test at every such prime. -/
theorem smallest_recoded {α : Type*} (f : ℤ → α) (x : ℤ) (pos : 0 ≤ x)
    (worksAt : ∀ q : ℕ, ∀ [Fact q.Prime], 7 ≤ q →
      (f (count q 1 x) = f (count q 5 x) ↔ ∀ u : ℤ, count q 1 u = count q 5 (5*u))) :
    11 ≤ x := by
  have : Fact (Nat.Prime 59) := ⟨by decide⟩
  have : Fact (Nat.Prime 73) := ⟨by decide⟩
  have tie := (worksAt 59 (by decide)).mpr
    ((one_mark 59 (by decide)).mp ((fixed_raw 59 (by decide)).mpr
      ((at_five 59 (by decide)).mpr (by decide))))
  have split : f (count 73 1 x) ≠ f (count 73 5 x) := by
    intro e
    have q := (worksAt 73 (by decide)).mp e
    rw [←one_mark 73 (by decide),fixed_raw 73 (by decide),at_five 73 (by decide)] at q
    omega
  by_contra! low
  interval_cases x <;> norm_num [count,rhs] at tie <;>
    norm_num [count,rhs] at split <;> grind


open Finset
noncomputable def signAt (i : ℕ) : ℤ := legendreSym p (rhs 1 i)

theorem negated (hp : 7 ≤ p) {i : ℕ} (hi : i ≤ p) :
    signAt p (p-i) = ZMod.χ₄ p * signAt p i := by
  unfold signAt
  rw [← legendreSym.at_neg (by omega : p ≠ 2)]
  unfold legendreSym
  congr 1
  unfold rhs
  push_cast [hi]
  rw [ZMod.natCast_self]
  ring

theorem inner_ne {i : ℕ} (lo : 2 ≤ i) (hi : i+1 < p) :
    signAt p i = 1 ∨ signAt p i = -1 := by
  have eq : rhs 1 i = ((↑(i-1:ℕ)) : ℤ)*↑i*↑(i+1:ℕ) := by
    unfold rhs
    push_cast [show 1 ≤ i by omega]
    ring
  have nz {n : ℕ} (a : 0<n) (b : n<p) : (↑(n:ℤ) : ZMod p) ≠ 0 :=
    mt (legendreSym.eq_zero_iff p _).mpr (small p a b)
  unfold signAt
  apply legendreSym.eq_one_or_neg_one
  rw [eq,Int.cast_mul,Int.cast_mul]
  exact mul_ne_zero (mul_ne_zero (nz (by omega) (by omega)) (nz (by omega) (by omega)))
    (nz (by omega) (by omega))

noncomputable def half (k : ℕ) := ∑ j ∈ range k, signAt p (j+1)

theorem paired (hp : 7 ≤ p) {k : ℕ} (eq : p = k+k+1) :
    ∑ i ∈ range p, signAt p i = (1 + ZMod.χ₄ p) * half p k := by
  have step : ∑ j ∈ range k, signAt p (k+j+1) = ZMod.χ₄ p * half p k := by
    unfold half
    rw [←sum_range_reflect (fun i => signAt p (k+i+1)) k,mul_sum]
    refine sum_congr rfl ?_
    intro i hi
    have h := mem_range.mp hi
    rw [show k+(k-1-i)+1=p-(i+1) by omega]
    exact negated p hp (by omega)
  have zero : signAt p 0 = 0 := by simp [signAt,rhs]
  conv_lhs => arg 1; rw [eq]
  rw [sum_range_succ',zero,add_zero,sum_range_add,step,add_mul,one_mul]
  rfl

theorem parity (hp : 7 ≤ p) (hm : p%4=1) {k : ℕ} (eq : p=k+k+1) :
    half p k ≠ 0 := by
  have sumdiv : (2:ℤ) ∣ ∑ i ∈ range (k-1), (signAt p (i+1+1)-1) := by
    refine Finset.dvd_sum ?_
    intro i hi
    have h := mem_range.mp hi
    rcases inner_ne p (i:=i+1+1) (by omega) (by omega) with e|e <;> rw [e] <;> decide
  have first : signAt p 1 = 0 := by simp [signAt,rhs]
  have s : half p k = ∑ i ∈ range (k-1), signAt p (i+1+1) := by
    unfold half
    conv_lhs => arg 1; rw [show k = k-1+1 by omega]
    rw [sum_range_succ',first,add_zero]
  rw [sum_sub_distrib,←s,sum_const,card_range,nsmul_eq_mul,mul_one] at sumdiv
  omega

theorem vanish (hp : 7 ≤ p) :
    ∑ i ∈ range p, signAt p i = 0 ↔ p%4=3 := by
  have odd := (show Nat.Prime p from Fact.out).eq_two_or_odd.resolve_left (by omega)
  have eq : p=p/2+p/2+1 := by omega
  rw [paired p hp eq]
  rcases (show p%4=1 ∨ p%4=3 by omega) with one|three
  · rw [ZMod.χ₄_nat_one_mod_four one]
    have nz := parity p hp one eq
    omega
  · rw [ZMod.χ₄_nat_three_mod_four three]
    simp [three]

/-- Sum the affine counts once in the common coordinate, then add infinity. -/
noncomputable def total (d : ℤ) : ℤ := 1 + ∑ i ∈ range p, count p d (d*i)

theorem total_eq (hp : 7≤p) :
    total p 1 = total p 5 ↔ p%4=3 ∨ legendreSym p 5 = 1 := by
  have decomp (i : ℕ) : count p 5 (5*i) = legendreSym p 5 * signAt p i + 1 := by
    have s := aligned p hp i
    rw [show count p 1 i - 1 = signAt p i by simp [count,signAt]] at s
    omega
  unfold total
  simp only [decomp,one_mul,add_right_inj]
  have fix (i : ℕ) : count p 1 i = signAt p i+1 := rfl
  simp_rw [fix]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,add_left_inj,← vanish p hp]
  constructor
  · intro h
    by_cases e : ∑ i ∈ range p, signAt p i = 0
    · exact Or.inl e
    exact Or.inr (mul_right_cancel₀ e (h.symm.trans (one_mul _).symm))
  · rintro (e|e) <;> simp [e]

theorem totals_split (hp : 7 ≤ p) :
    total p 1 ≠ total p 5 ↔ p%20=13 ∨ p%20=17 := by
  have odd := (show Nat.Prime p from Fact.out).eq_two_or_odd.resolve_left (by omega)
  have ne : p%5 ≠ 0 := by
    intro e
    have h := (show Nat.Prime p from Fact.out).eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero e)
    omega
  rw [Ne,total_eq p hp,at_five p hp]
  rw [←Nat.mod_mod_of_dvd p (by decide : 2 ∣ 20)] at odd
  rw [←Nat.mod_mod_of_dvd p (by decide : 5 ∣ 20)] at ne
  rw [←Nat.mod_mod_of_dvd p (by decide : 5 ∣ 20),←Nat.mod_mod_of_dvd p (by decide : 4 ∣ 20)]
  have lim := Nat.mod_lt p (by decide : 0 < 20)
  interval_cases p%20 <;> omega


theorem backwards (hp : 7 ≤ p) (minus : p%4=3) (flip : legendreSym p 5 = -1)
    (u : ℤ) : count p 1 u = count p 5 (5*(-u)) := by
  have e := aligned p hp (-u)
  rw [flip] at e
  have pair : count p 1 (-u) - 1 = -(count p 1 u - 1) := by
    simp only [count,add_sub_cancel_right]
    rw [show rhs 1 (-u) = -rhs 1 u by unfold rhs;ring,
      legendreSym.at_neg (by omega : p ≠ 2), ZMod.χ₄_nat_three_mod_four minus,neg_one_mul]
  rw [pair] at e
  omega

/-- Raw address 1 tells the source identities apart even when the
requested tables agree. -/
theorem source_at_one (hp : 7 ≤ p) : count p 1 1 ≠ count p 5 1 := by
  have two : legendreSym p 2 ≠ 0 := small p (a:=2) (by decide) (by omega)
  have three : legendreSym p 3 ≠ 0 := small p (a:=3) (by decide) (by omega)
  have neg : legendreSym p (-1) ≠ 0 := by
    rw [Ne,legendreSym.eq_zero_iff]
    simp
  unfold count
  rw [show rhs 1 1=0 by decide,show rhs 5 1=(-1)*(2*(2*(2*3))) by decide,
      legendreSym.at_zero]
  simp only [legendreSym.mul,ne_eq,add_left_inj]
  exact Ne.symm (mul_ne_zero neg (mul_ne_zero two (mul_ne_zero two (mul_ne_zero two three))))

/-- A sufficient test under a weaker contract. When the receiver is
allowed to use p to decide whether to expose the count, address 1 suffices. -/
noncomputable def conditional (d : ℤ) : Bool :=
  decide (p % 5 = 2 ∨ p % 5 = 3) && decide (count p d 1 = 1)

theorem gated (hp : 7 ≤ p) :
    conditional p 1 = conditional p 5 ↔ ∀ u : ℤ, count p 1 u = count p 5 (5*u) := by
  have e : count p 1 1 = 1 := by simp [count,rhs]
  have other : count p 5 1 ≠ 1 := fun h => source_at_one p hp (e.trans h.symm)
  have ne : p%5 ≠ 0 := by
    intro r
    have h := (show Nat.Prime p from Fact.out).eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero r)
    omega
  rw [←one_mark p hp,fixed_raw p hp, at_five p hp]
  simp [conditional,e,other]
  omega

#print axioms as_roots
#print axioms nonzero
#print axioms small
#print axioms square_two
#print axioms at_eleven
#print axioms at_five
#print axioms fixed_raw
#print axioms aligned
#print axioms one_mark
#print axioms works
#print axioms smallest
#print axioms one_bit
#print axioms smallest_recoded
#print axioms negated
#print axioms inner_ne
#print axioms paired
#print axioms parity
#print axioms vanish
#print axioms total_eq
#print axioms totals_split
#print axioms backwards
#print axioms source_at_one
#print axioms gated
end PrimeWorkshop.Eleven
