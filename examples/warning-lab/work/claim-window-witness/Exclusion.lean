import Universal
noncomputable section
namespace Window.Witness
open Polynomial Window.K Window.Warning Window.FiniteHits Window.Slots Window.Settling
open Window.Difference (cost)
open Window.Roots (perStep tight_pair)

-- The later position has at least this much binary divisibility.
-- Written without subtraction, so it also works at small positions.
def Rich (k e y : ℕ) :=
  ∀ b, b+cost k ≤ (e+1)*y.log2 → (2:ℤ)^b ∣ (cleared k).eval (y:ℤ)

theorem hit_rich {k y : ℕ} (pk : 0<k) (hit : Extra y k) : Rich k (k-1) y := by
  intro b le
  rw [Nat.sub_add_cancel pk] at le
  exact hit_size hit le

theorem has_pair {k e u a v m j d L : ℕ} (pk : 0<k) (h : Fits k e u a v m j d L) :
    ∃ A B : ℤ[X], Box A d (2^(L+1)) ∧ Box B d (2^(L+1)) ∧
      (A≠0 ∨ B≠0) ∧ Diagonal (cleared k) m A B := by
  apply tight_pair (k:=k) (L:=L) pk rfl
  have z := congrArg (fun n => n*L) h.room
  have pay := h.pigeon
  unfold entry at pay
  nlinarith only [z,pay]

theorem impossible {T : Type} [CommRing T] [IsDomain T] [CharZero T] {r : Finset T}
    {k e x y a : ℕ} (hk : 3≤k) (full : r.card=k) (zeros : Zeros (cleared k) r)
    (pos : 0<x) (rich : Rich k e y) (eq : x ≡ y [MOD 2^a])
    (afford : Possible k e x.log2 a y.log2) : False := by
  obtain ⟨m,j,d,L,h⟩ := afford
  obtain ⟨A,B,sa,sb,ne,diag⟩ := has_pair (by omega) h
  have small : d<(r.card-1)*m := by rw [full];exact (h.degree hk).2
  have room : 2*d<r.card*(m-1)+(j+(k-1)) := by
    have p := h.positive
    have z : k*(m-1)+k=k*m := by
      rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel p]
    rw [full]
    have t := h.room
    omega
  obtain ⟨i,le,nz⟩ := witness zeros h.positive diag ne sa.deg sb.deg small room
    x y (nonzero_row k x)
  let b := base x.log2 d L + y.log2
  have paid : b+cost k≤(e+1)*y.log2 := by
    have q := h.later
    rw [Nat.add_mul,one_mul]
    unfold b
    omega
  have charge : b ≤ a*(m-i) := by
    have take := Nat.mul_le_mul_left a le
    have big := h.shared
    unfold b
    rw [Nat.mul_sub]
    omega
  rw [Nat.modEq_iff_dvd] at eq
  have dv := binary_divides diag x y i b a (rich b paid) (by exact_mod_cast eq) charge
  have upper := value_size sa sb x y i pos
  have strict : d*(x.log2+3)+(L+1)+(y.log2+1)<b := by unfold b base;omega
  exact (Nat.pow_lt_pow_right (by decide : 1<2) strict).not_ge
    ((absolute_floor nz dv).trans upper)

-- No power-of-two premise at the first row. Only its residue is used.
theorem no_later_hit {k x y a : ℕ} (hk : 3≤k) (px : 0<x)
    (pass : Pass k (k-1) x.log2 a) (large : threshold k≤y.log2)
    (enough : cutoff k (k-1) x.log2 a≤y.log2) (matchXY : x ≡ y [MOD 2^a]) :
    ¬ Extra y k := by
  intro h
  obtain ⟨_,full,zeros⟩ := earned_roots (by omega : 2≤k) h large
  exact impossible hk full zeros px (hit_rich (by omega) h) matchXY (all_later pass _ enough)

end Window.Witness
