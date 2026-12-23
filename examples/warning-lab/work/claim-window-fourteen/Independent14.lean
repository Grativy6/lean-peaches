import Parity14
noncomputable section
namespace Fourteen
open Polynomial Finset

-- The reduced exponents are obtained by removing a common low bit
-- from each position and halving. Equality persists at that scale.
def halfE (a : V) : V := fun j => a j / 2
def bitE (a : V) : V := fun j => a j % 2

theorem unit_half (u : J → Dˣ) (x : V) :
    unitProduct u x = unitProduct u (halfE x)^2 * unitProduct u (bitE x) := by
  unfold unitProduct
  rw [← prod_pow,← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  rw [← pow_mul _ (halfE x j) 2,← pow_add]
  exact congrArg (fun n : ℕ => ((u j:D)^2)^n)
    (show x j = halfE x j*2 + bitE x j by unfold bitE halfE; omega)

theorem dot_half (v x : V) : dot v x = 2*dot v (halfE x)+dot v (bitE x) := by
  unfold dot
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have hh : x j = 2 * halfE x j + bitE x j := by unfold bitE halfE; omega
  calc
    _ = v j * (2 * halfE x j + bitE x j) := congrArg (v j * ·) hh
    _ = _ := by ring

theorem independent (v e : Table) (b : Back) (inv : Inverse v e b)
    (u : L → J → Dˣ) (he : ∀ i j, rz 27 ((u i j:D)^2) = 25^(e i j))
    (x y : V) (hv : ∀ i, dot (v i) x = dot (v i) y)
    (hu : ∀ i, unitProduct (u i) x = unitProduct (u i) y) : x = y := by
  suffices aux : ∀ m : ℕ, ∀ a d : V, (∀ j, a j < m ∧ d j < m) →
      (∀ i, dot (v i) a = dot (v i) d) →
      (∀ i, unitProduct (u i) a = unitProduct (u i) d) → a=d by
    exact aux (univ.sup x + univ.sup y + 1) x y (fun j => by
      have hx := le_sup (f:=x) (mem_univ j)
      have hy := le_sup (f:=y) (mem_univ j)
      omega) hv hu
  intro m
  induction m with
  | zero => intro a d bd; have := bd 0; omega
  | succ m ih =>
    intro a d bd ev eu
    have low : bitE a = bitE d := by
      apply _root_.funext
      apply parity _ _ _ inv a d ev
      intro i
      apply pow25
      rw [← unit_sig _ _ (he i), ← unit_sig _ _ (he i),eu]
    by_cases mz : m=0
    · subst m;ext j;have := bd j;omega
    have hh : halfE a = halfE d := by
      apply ih
      · intro j; have := bd j; unfold halfE; omega
      · intro i
        have h := ev i
        rw [dot_half _ a,dot_half _ d, low] at h
        omega
      · intro i
        have h := eu i
        rw [unit_half _ a,unit_half _ d,low] at h
        exact unit_sq (u i) _ _ (mul_right_cancel₀ (unit_nonzero _ _) h)
    ext j
    have q := congrFun low j
    have w := congrFun hh j
    unfold bitE at q
    unfold halfE at w
    omega

theorem impossible (g : J → Poly) (hg : ∀ j, Pure (g j)) (r : H → D) {a z : D} (hr : LocalFrame r a z)
    (ix : L → H) (v e : Table) (b : Back) (inv : Inverse v e b)
    (readings : ∀ i j, ∃ u : Dˣ, see (r (ix i)) (g j) = (u:D)*2^(v i j) ∧
        rz 27 ((u:D)^2) = 25^(e i j)) : False := by
  choose u spec using readings
  obtain ⟨x,y,ne,eq⟩ := dependent g hg hr
  apply ne
  have E (i : L) (a : V) :
      see (r (ix i)) (word g a) =
      ((∏ j, (u i j)^(a j):Dˣ):D) * 2^(dot (v i) a) := by
    rw [word_at _ (hr.roots _)]
    simp only [fun j => (spec i j).1,mul_pow,prod_mul_distrib,dot]
    congr 1
    rw [← prod_pow_eq_pow_sum]
    apply prod_congr rfl
    intro j _
    rw [← pow_mul]
  apply independent _ _ _ inv u (fun i j => (spec i j).2)
  · intro i
    have h := eq (ix i)
    rw [E,E] at h
    exact IsDiscreteValuationRing.unit_mul_pow_congr_pow irr2 irr2 _ _ _ _ h
  · intro i
    have h := eq (ix i)
    rw [E,E] at h
    have w := IsDiscreteValuationRing.unit_mul_pow_congr_unit irr2 _ _ _ _ h
    have z := congrArg (fun t : Dˣ => (t:D)^2) w
    change (∏ j, ((u i j:D)^(x j)))^2 = (∏ j, ((u i j:D)^(y j)))^2 at z
    simp only [← prod_pow, ← pow_mul] at z
    simpa only [unitProduct,← pow_mul,Nat.mul_comm 2] using z

end Fourteen
