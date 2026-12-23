import BinaryClasses
noncomputable section
namespace Window.Witness
open Window.K Window.Settling Window.Slots Window.Warning Window.Rung

def Plenty (k q n : ℕ) := 2^(q*n.log2) ∣ ways n k

-- A witness in the same residue class can stop later candidates even
-- when neither count is assumed to be a power.
theorem stop_plenty {m q x y : ℕ} (hk : 3≤2^m) (pq : 3≤q) (px : 0<x)
    (h : Pass (2^m) (q-1) x.log2 (q*x.log2))
    (earlier : Plenty (2^m) q x) (same : x%2^m=y%2^m)
    (le : x.log2≤y.log2)
    (large : cutoff (2^m) (q-1) x.log2 (q*x.log2) ≤ y.log2) :
    ¬ Plenty (2^m) q y := by
  intro later
  have dv : 2^(q*x.log2) ∣ ways y (2^m) :=
    dvd_trans (Nat.pow_dvd_pow _ (Nat.mul_le_mul_left q le)) later
  have eq := shared_low same earlier dv
  have ok : Rich (2^m) (q-1) y := count_rich (by rw [Nat.sub_add_cancel (by omega : 1≤q)];exact later)
  obtain ⟨_,size,zeros⟩ := binary_roots m
  exact impossible hk size zeros px ok (eq.of_dvd (Nat.pow_dvd_pow _ (Nat.le_add_left _ _)))
    (all_later h _ large)

theorem bounded_class {m q : ℕ} (hk : 3≤2^m) (pq : 3≤q) (pass : Pays (2^m) (q-1) q)
    (i : Fin (2^m)) : Set.Finite {x : ℕ | Plenty (2^m) q x ∧ x%2^m=i.val} := by
  obtain ⟨N,h⟩ := pass
  by_cases exists_big : ∃ x : ℕ, 2^N≤x ∧ Plenty (2^m) q x ∧ x%2^m=i.val
  · obtain ⟨x,large,earlier,baseEq⟩ := exists_big
    have px := (Nat.two_pow_pos N).trans_le large
    let M := max x.log2 (cutoff (2^m) (q-1) x.log2 (q*x.log2))
    apply (Set.finite_Iio (2^M)).subset
    rintro y ⟨later,e⟩
    change y < 2^M
    apply lt_of_not_ge
    intro ge
    have pay : M≤y.log2 := (Nat.le_log2 ((Nat.two_pow_pos _).trans_le ge).ne').mpr ge
    exact stop_plenty hk pq px (h _ ((Nat.le_log2 px.ne').mpr large)) earlier (baseEq.trans e.symm)
      (max_le_iff.mp pay).1 (max_le_iff.mp pay).2 later
  · apply (Set.finite_Iio (2^N)).subset
    exact fun n hn => lt_of_not_ge fun le => exists_big ⟨n,le,hn⟩

theorem finite_plenty {m q : ℕ} (hk : 3≤2^m) (pq : 3≤q) (rate : 2^m+2 < 2*q) :
    Set.Finite {n : ℕ | Plenty (2^m) q n} := by
  have pass := (toward_same (by omega : 0<q) _).mpr rate
  apply (Set.finite_iUnion (bounded_class hk pq pass)).subset
  intro n hn
  exact Set.mem_iUnion.mpr ⟨⟨n%2^m,Nat.mod_lt _ (Nat.two_pow_pos _)⟩,hn,rfl⟩

theorem ten_zeros : Set.Finite {n : ℕ | 2^(10*n.log2) ∣ ways n 16} :=
  finite_plenty (m:=4) (q:=10) (by decide) (by decide) (by decide)

end Window.Witness
