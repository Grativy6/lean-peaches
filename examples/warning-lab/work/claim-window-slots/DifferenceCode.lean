import AtDepth
noncomputable section
namespace Window.Slots
open Polynomial Window.FiniteHits

abbrev Lists (a b k : ℕ) := Row a (digits k) × Row b (digits k)

def pair {k a b : ℕ} (G H : ℤ[X]) (u : Lists a b k) :=
  build u.1 * G + build u.2 * H

theorem size_product {k a : ℕ} {G : ℤ[X]} (sm : Small k G) (ha : a<k)
    (u : Row a (digits k)) (i : ℕ) (le : i≤2*k) :
    ((build u*G).eval (i:ℤ)).natAbs ≤ 2^(digits k+3*samples k) := by
  rw [eval_mul,Int.natAbs_mul]
  have h := eval_bound ((build_box u).widen ha.le le_rfl) i le
  apply (Nat.mul_le_mul h (sm i le)).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem size_pair {k a b : ℕ} {G H : ℤ[X]} (sg : Small k G) (sh : Small k H)
    (ha : a<k) (hb : b<k) (u : Lists a b k) (i : ℕ) (le : i≤2*k) :
    ((pair G H u).eval (i:ℤ)).natAbs ≤ 2^(digits k+3*samples k+1) := by
  rw [pair,eval_add,pow_succ,mul_two]
  exact (Int.natAbs_add_le _ _).trans
    (Nat.add_le_add (size_product sg ha _ _ le) (size_product sh hb _ _ le))

theorem diff_size {k a b : ℕ} {G H : ℤ[X]} (sg : Small k G) (sh : Small k H)
    (ha : a<k) (hb : b<k) (u v : Lists a b k) (i j : ℕ) (le : i≤2*k) (lt : j≤2*k) :
    ((pair G H u).eval (i:ℤ)-(pair G H v).eval (j:ℤ)).natAbs ≤
    2^(digits k+3*samples k+2) := by
  rw [pow_succ,mul_two]
  exact (Int.natAbs_sub_le _ _).trans
    (Nat.add_le_add (size_pair sg sh ha hb _ _ le) (size_pair sg sh ha hb _ _ lt))

-- Record only the differences from the zero sample.
def display {k a b : ℕ} (G H : ℤ[X]) (u : Lists a b k) (i : Fin (a+b+1)) :=
  signed (digits k+3*samples k+2) ((pair G H u).eval ((i.val+1:ℕ):ℤ)-
    (pair G H u).eval ((0:ℕ):ℤ))

theorem duplicated {k a b : ℕ} (G H : ℤ[X]) (ha : a<k) (hb : b<k) :
    ∃ u v : Lists a b k, u≠v ∧ display G H u = display G H v := by
  apply Fintype.exists_ne_map_eq_of_card_lt
  simp only [Lists,Row,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    ←pow_mul,←pow_add]
  apply Nat.pow_lt_pow_right (by decide : 1<2)
  rw [show digits k + 3*samples k + 2 + 2 = digits k + price k by unfold price;omega]
  exact more_inputs ha hb

theorem equal_at {k a b : ℕ} {G H : ℤ[X]} (sg : Small k G) (sh : Small k H)
    (ha : a<k) (hb : b<k) {u v : Lists a b k} (same : display G H u=display G H v)
    (i : Fin (a+b+2)) : ((pair G H u - pair G H v).eval (i.val:ℤ)) =
        (pair G H u - pair G H v).eval 0 := by
  rcases i with ⟨_|j,hj⟩
  · rfl
  have dot (w : Lists a b k) := diff_size sg sh ha hb w w (j+1) 0 (by omega) (by omega)
  have e := signed_inj (dot u) (dot v) (congrFun same ⟨j,by omega⟩)
  rw [eval_sub,eval_sub]
  change (pair G H u).eval ((j+1:ℕ):ℤ) - (pair G H v).eval ((j+1:ℕ):ℤ) = _
  rw [Nat.cast_zero] at e
  omega

theorem degree_pair {k a b : ℕ} {G H : ℤ[X]} (g : G.natDegree=b+1) (h : H.natDegree=a+1)
    (u : Lists a b k) : (pair G H u).natDegree ≤ a+b+1 := by
  apply (natDegree_add_le _ _).trans
  have sa := (build_box u.1).deg
  have sb := (build_box u.2).deg
  exact max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))

theorem constant_pair {k a b : ℕ} {G H : ℤ[X]} (sg : Small k G) (sh : Small k H)
    (g : G.natDegree=b+1) (h : H.natDegree=a+1) (ha : a<k) (hb : b<k)
    {u v : Lists a b k} (same : display G H u=display G H v) :
    pair G H u - pair G H v = C ((pair G H u - pair G H v).eval 0) := by
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f:=fun i : Fin (a+b+2) => (i.val:ℤ)) (by intro i j e;exact Fin.ext (Int.ofNat_inj.mp e))
  · intro i
    rw [eval_sub,eval_C,equal_at sg sh ha hb same i,sub_self]
  · rw [Fintype.card_fin]
    have e := (natDegree_sub_le _ _).trans (max_le (degree_pair g h u) (degree_pair g h v))
    apply lt_of_le_of_lt (natDegree_sub_le _ _) _
    rw [natDegree_C]
    omega

end Window.Slots
