import RegularValue

namespace Stripes.Lift
open Finset Setting

/-- The two coefficient orders must hold on exactly the same congruence
    class. The low residue b is arbitrary, including zero. -/
structure Chosen (r t b u N k : ℕ) (s : Finset ℕ) : Prop where
  low : k % J r = b
  large : A r ≤ k
  weight : OrderTwo (A r+(u-L r)) (w k (A r))
  special : OrderTwo (J r) (w k (J r))
  reg : OrderTwo (width r t N) (regular r s k)

variable {r t b : ℕ} {s : Finset ℕ}

theorem Setting.prepare (C : Setting r t s) (full : range (2^L r) ⊆ s) (small : b < J r) :
    ∃ B u : ℕ, B < 2^L r ∧ B % 2^(r+1) = J r+b ∧ L r ≤ u ∧
      OrderTwo (J r+(u-r)) (Window.K.ways (A r) B) ∧
      ∀ N : ℕ, u < N → ∃ K < 2^(N+1),
        ∀ k : ℕ, k % 2^(N+1) = K → Chosen r t b u N k s := by
  obtain ⟨B,lim,rem,dv⟩ := C.first_lift small
  have all : range (B+1) ⊆ s := (range_mono lim).trans full
  have pos : 0 < (Window.K.ways (A r) B:ℤ) := by exact_mod_cast Window.K.positive _ _
  obtain ⟨z,cost⟩ := OrderTwo.exists_of_ne pos.ne'
  have ord := C.value_order all small lim rem cost
  have le := ord.le dv
  unfold width at le
  have start := r_lt_L r
  let u := z+r-J r
  have low : L r ≤ u := by unfold u;omega
  have eq : J r+(u-r)=z := by unfold u;omega
  refine ⟨B,u,lim,rem,low,eq.symm ▸ cost,?_⟩
  intro N after
  have value : OrderTwo (width r t u) (regular r s B) := by
    rw [width,add_assoc,eq]
    exact ord
  obtain ⟨K,Kbound,Krem,hK⟩ := C.prescribe lim low value after
  refine ⟨K,Kbound,?_⟩
  intro k hk
  have high : k%2^(u+1)=2^u+B := by
    rw [← Nat.mod_mod_of_dvd k (pow_dvd_pow _ (by omega : u+1 ≤ N+1)),hk,Krem]
  have first := inherit rem low high
  have base : k % J r = b := by
    unfold J at small first ⊢
    rw [← Nat.mod_mod_of_dvd k (pow_dvd_pow 2 (Nat.le_succ r)),first,
      Nat.add_mod_left,Nat.mod_eq_of_lt small]
  have hb := forced_ge rem
  have big := forced_ge high
  have larger := Nat.pow_le_pow_right (by decide : 0 < 2) low
  have size : A r ≤ k := by unfold A J;omega
  exact ⟨base,size,weight_order small lim rem low high,special_weight small first,hK k hk⟩

/-- The size estimate to be proved separately. -/
def Room (r : ℕ) : Prop :=
  ∀ B : ℕ, B < 2^L r → ¬(2:ℤ)^(2^L r) ∣ (Window.K.ways (A r) B:ℤ)

theorem Setting.with_room (C : Setting r t s) (full : range (2^L r) ⊆ s)
    (small : b < J r) (available : Room r) :
    ∃ u : ℕ, L r ≤ u ∧ u+2*J r < A r+r ∧
      ∀ N : ℕ, u < N → ∃ K < 2^(N+1),
        ∀ k : ℕ, k % 2^(N+1) = K → Chosen r t b u N k s := by
  obtain ⟨B,u,bound,_,le,ord,action⟩ := C.prepare full small
  have high : J r+(u-r) < 2^L r := by
    by_contra! bad
    exact available B bound (dvd_trans (pow_dvd_pow _ bad) ord.lower)
  refine ⟨u,le,?_,action⟩
  have := r_lt_L r
  unfold A
  omega

end Stripes.Lift
