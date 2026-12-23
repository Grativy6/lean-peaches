import Nonvanishing
import Mathlib.Algebra.Polynomial.Roots

noncomputable section
namespace Window.Slots
open Polynomial Window.Settling Window.FiniteHits Finset
variable {T : Type} [CommRing T]

def around (z : T) (P : ℤ[X]) := taylor z (P.map (Int.castRingHom T))

theorem around_coeff (z : T) (P : ℤ[X]) (i : ℕ) :
    (around z P).coeff i = aeval z (hasseDeriv i P) := by
  rw [around,taylor_coeff,aeval_def,←eval_map]
  simp [hasseDeriv_map]

theorem around_mul (z : T) (P Q : ℤ[X]) :
    around z (P*Q) = around z P * around z Q := by
  rw [around,Polynomial.map_mul,taylor_mul];rfl

theorem around_const (z : T) (a : ℤ) : around z (C a) = C (a:T) := by
  rw [around,map_C,taylor_C];rfl

theorem wr_around (z : T) (P Q : ℤ[X]) :
    around z (wr P Q) = wr (around z P) (around z Q) := by
  rw [around,wr,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,
    ←derivative_map,←derivative_map]
  exact wr_at _ _ _

-- Count orders over any characteristic-zero domain. No division
-- by differences of roots or passage to a field is needed.
theorem count_bill [IsDomain T] (P : T[X]) (s : Finset T) :
    ∑ z ∈ s, rootMultiplicity z P ≤ P.natDegree := by
  classical
  simp only [←count_roots]
  have e : (∑ z ∈ P.roots.toFinset, P.roots.count z) =
      ∑ z ∈ s ∪ P.roots.toFinset, P.roots.count z := by
    apply sum_subset (subset_union_right)
    intro z _ nz
    exact Multiset.count_eq_zero_of_notMem (by simpa using nz)
  apply le_trans (sum_le_sum_of_subset (f:=fun z => P.roots.count z)
    (subset_union_left (s₁:=s) (s₂:=P.roots.toFinset)))
  rw [←e,Multiset.toFinset_sum_count_eq]
  exact card_roots' _

theorem order_at [CharZero T] {P : ℤ[X]} (p : P≠0) {m : ℕ} {z : T}
    (h : X^m ∣ around z P) : m ≤ rootMultiplicity z (P.map (Int.castRingHom T)) := by
  have nz := (Polynomial.map_ne_zero_iff (f:=Int.castRingHom T) Int.cast_injective).mpr p
  apply (le_rootMultiplicity_iff nz).mpr
  obtain ⟨Q,e⟩ := h
  refine ⟨taylor (-z) Q,?_⟩
  have eq := congrArg (taylor (-z)) e
  rw [around,taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_pow,
    taylor_X,map_neg,←sub_eq_add_neg] at eq
  exact eq

variable [CharZero T]

theorem charge {P : ℤ[X]} {m : ℕ} (ne : P≠0) (s : Finset T)
    (h : ∀ z∈s, X^m ∣ around z P) :
    s.card*m ≤ ∑ z ∈ s, rootMultiplicity z (P.map (Int.castRingHom T)) := by
  rw [←smul_eq_mul,←sum_const]
  exact sum_le_sum fun z hz => order_at ne (h z hz)

variable [IsDomain T]

theorem many {P : ℤ[X]} {m : ℕ} (ne : P≠0) (s : Finset T)
    (h : ∀ z∈s, X^m ∣ around z P) : s.card*m ≤ P.natDegree := by
  exact (charge ne _ h).trans ((count_bill (P.map (Int.castRingHom T)) s).trans natDegree_map_le)

theorem extra {P : ℤ[X]} {m b : ℕ} (ne : P≠0) (s : Finset T)
    (h : ∀ z∈s, X^m ∣ around z P) {x : ℤ} (out : (x:T) ∉ s)
    (localOrder : X^b ∣ taylor x P) : s.card*m+b ≤ P.natDegree := by
  classical
  have o : X^b ∣ around (x:T) P := by
    have a := map_dvd (Polynomial.mapRingHom (Int.castRingHom T)) localOrder
    change (X^b : ℤ[X]).map _ ∣ (taylor x P).map _ at a
    rwa [Polynomial.map_pow,map_X,map_taylor] at a
  have u := count_bill (P.map (Int.castRingHom T)) (insert (x:T) s)
  rw [sum_insert out,add_comm] at u
  exact (Nat.add_le_add (charge ne s h) (order_at ne o)).trans (u.trans natDegree_map_le)

end Window.Slots
