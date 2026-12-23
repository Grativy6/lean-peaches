import RunDepthRange

noncomputable section
namespace Stripes.RunMass
open Center Run Finset Moments

variable {n p a k e c t v : ℕ}

/-- Extract the explicit accuracy from an existing small witness. -/
theorem trial_high (trial : pass a p 0 k e c t v) :
    a ≤ k ∧ k < 2^e ∧ k%2=0 ∧ e+1=t+p ∧ 2*t ≤ a ∧ High (moment a k 1) t := by
  simp only [pass,decide_eq_true_eq,stage_eq,first,onDisk_coeff,Polynomial.taylor_coeff_zero,
    pow_zero,mul_one] at trial
  obtain ⟨fit,lt,rem,_,price,_,small,enough,tall,num,den⟩ := trial
  obtain ⟨m,ord⟩ := OrderTwo.exists_of_ne (show (base c).eval (a:ℤ)≠0 by
    intro z;exact den (by rw [z];simp))
  have cheap : m ≤ v := by
    by_contra! more
    exact den (dvd_trans (pow_dvd_pow _ more) ord.lower)
  have value := (high_int.mpr num).div (of_order ord)
  rw [← scaled _ _ _ small,mul_div_cancel_right₀ _ (of_order ord).ne] at value
  have extra := short_change small fit enough tall
  exact ⟨fit,lt,rem,price,tall,by
    simpa using extra.add (value.of_le (by omega : (t:ℤ) ≤ ((v+t:ℕ):ℤ)-m))⟩

/-- The first short witness can be much smaller than the full
    entrance word. Its low digits already fix the borrow count. -/
theorem extend_trial (g : Shape a n p) (trial : pass a p 0 k e c t v) :
    ∃ x, x%2=0 ∧ Qualifies x a p ∧ Run.cost x a=Run.cost k a := by
  obtain ⟨fit,small,even,price,cap,fee⟩ := trial_high trial
  have above : p < a := lt_of_lt_of_le Nat.lt_two_pow_self
    ((Nat.le_add_right _ 2).trans g.size.1)
  have gap := g.gap
  obtain ⟨x,lt,rem,hit⟩ := g.lift (by decide : 0 < 2) (3*a+p) (by omega)
  have same : k%2^e=x%2^e := (g.reflect (even.trans rem.symm)).mp
    ((hit.of_le (by omega : (t:ℤ) ≤ ((3*a+p:ℕ):ℤ)+1-p) |>.sub fee).of_le (by omega))
  have inside : a ≤ k%2^e := by rwa [Nat.mod_eq_of_lt small]
  have bill := equal_cost inside same
  rw [same] at inside
  have large := inside.trans (Nat.mod_le _ _)
  have low := (Nat.factorization_choose_le_log (n:=x) (p:=2) (k:=a)).trans_lt
    (Nat.log_lt_of_lt_pow (by omega) lt)
  refine ⟨x,rem,⟨large,hit.of_le ?_⟩,bill.symm⟩
  unfold target Run.level Run.cost
  omega

def carries (a k e : ℕ) : ℕ :=
  ((Ico 1 e).filter (fun j => 2^j ≤ a%2^j+(k-a)%2^j)).card

def inputCost (n p : ℕ) :=
  let z := (tableAt n p).1
  address n p + carries (address n p) z.k z.e

def tabDepth (n p : ℕ) := (inputCost n p+p+1)/2
def tabCount (n p : ℕ) :=
  if inputCost n p+p-1-tabDepth n p=tabDepth n p-1 then 4 else 6

theorem measured (low : 3 ≤ p) (high : p < n) (small : n ≤ 16) :
    depth n p=tabDepth n p ∧ rate n p=tabCount n p := by
  have g := address_shape low high
  have test := table_pass ⟨n,by omega⟩ ⟨p,by omega⟩ low high
  simp only [both,Bool.and_eq_true,Trial.ok] at test
  obtain ⟨x,even,hit,bill⟩ := extend_trial g test.1
  obtain ⟨le,bound,_⟩ := trial_high test.1
  have lower : address n p ≤ (tableAt n p).1.k%2^(tableAt n p).1.e := by
    rwa [Nat.mod_eq_of_lt bound]
  have ready : Run.cost x (address n p)=inputCost n p := by
    rw [bill,Run.cost,borrow_cut lower]
    rfl
  have eq := rate_eq low high hit even
  have dep : depth n p=tabDepth n p := by rw [eq.1,Run.level,ready];rfl
  refine ⟨dep,?_⟩
  rw [eq.2,Run.width,← eq.1,dep,ready]
  rfl

end Stripes.RunMass
