import FixedPair
noncomputable section
namespace Window.Slots
open Polynomial Window.FiniteHits Window.Settling Window.Difference

theorem one_of_two {k x y : ℕ} {T : Type} [CommRing T] [IsDomain T] [CharZero T]
    {s : Finset T} {A B : ℤ[X]} (hk : 16≤k)
    (zeros : Zeros (cleared k) s) (full : s.card=k)
    (diag : Diagonal (cleared k) 20 A B) (ne : A≠0 ∨ B≠0)
    (p : Box A (13*k) (2^sizeBits k)) (q : Box B (13*k) (2^sizeBits k))
    (lo : budget k≤x.log2) :
    ∃ j ≤ 1, (hasseDeriv j (A+C (y:ℤ)*B)).eval (x:ℤ) ≠ 0 := by
  have w := wr_ne zeros diag ne p.deg q.deg (by rw [full];omega)
  by_contra! h
  have zero := h 0 (by decide)
  have one := h 1 le_rfl
  rw [hasseDeriv_zero'] at zero
  rw [hasseDeriv_one'] at one
  apply big_wr hk lo p q w
  rw [←wr_translate _ _ (y:ℤ),wr,eval_sub,eval_mul,eval_mul,one,zero,zero_mul,zero_mul,sub_self]

theorem budget_base {k : ℕ} (hk : 16≤k) :
    threshold k ≤ budget k := by
  have u : k ≤ cost k := Nat.le_mul_of_pos_right _ (by omega : 0<k.log2+2)
  have v := Nat.mul_le_mul_left k u
  unfold threshold budget depth price unitCost
  rw [sample_eq]
  nlinarith

theorem short_pay {k u : ℕ} (hk : 16≤k) (lo : budget k≤u) :
    3*(13*k)+sizeBits k+1 ≤ u := by
  have pos : 16≤cost k :=
    hk.trans (Nat.le_mul_of_pos_right _ (by omega : 0<k.log2+2))
  have h : 16*(13*k+1) ≤ unitCost k := by
    unfold unitCost
    nlinarith
  unfold budget at lo
  unfold sizeBits
  omega

theorem short_bill {k u v : ℕ} (hk : 16≤k) (lo : budget k≤u)
    (lower : (k-1)*u ≤ v) (upper : v < 4*k*u) :
    let b := 13*k*(u+3)+sizeBits k+(v+1)+1
    b + cost k ≤ k*v ∧ b ≤ (k-1)*u*19 := by
  intro b
  have pay := short_pay hk lo
  have cost : cost k≤u := by
    have h := (budget_base hk).trans lo
    unfold threshold at h
    rw [sample_eq] at h
    omega
  have ke : (k-1)*u+u=k*u := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  have first := Nat.mul_le_mul_left (k-1) lower
  have a : (k-1)*(k-1) ≥ 13*k+3 := by
    have e : k-1+1=k := by omega
    nlinarith
  have f := Nat.mul_le_mul_right u a
  have kv : (k-1)*v+v=k*v := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  have g := Nat.mul_le_mul_right u hk
  unfold b
  constructor
  · nlinarith only [pay,cost,first,f,kv]
  · nlinarith only [pay,upper,ke,g]

end Window.Slots
