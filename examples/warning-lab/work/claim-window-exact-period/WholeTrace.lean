import ExactLoss

namespace Window.Periods
open Window.K Window.Warning

def EqualThrough (m k x y w : ℕ) :=
  ∀ j<w, ways (x+j) k ≡ ways (y+j) k [MOD m]

def Readings (m k x : ℕ) := fun j => ways (x+j) k % m

theorem equal_start {x y : ℕ} (m k : ℕ) (le : x≤y) :
    EqualThrough m k x y k ↔ x ≡ y [MOD period m k] := by
  obtain ⟨D,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.modEq_iff_dvd' (Nat.le_add_right x D),Nat.add_sub_cancel_left,←window m k D x]
  constructor
  · intro h j l
    rw [Agree,Nat.add_right_comm]
    exact (h j l).symm
  · intro h j l
    rw [Nat.add_right_comm x D]
    exact (h j l).symm

theorem compare (m k x y : ℕ) :
    EqualThrough m k x y k ↔ x ≡ y [MOD period m k] := by
  rcases le_total x y with e|e
  · exact equal_start m k e
  · rw [Nat.ModEq.comm,←equal_start m k e]
    exact ⟨fun h j l => (h j l).symm,fun h j l => (h j l).symm⟩

theorem from_order {x y : ℕ} (m k : ℕ) (le : x≤y) (same : x ≡ y [MOD period m k]) :
    Readings m k x=Readings m k y := by
  obtain ⟨D,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.modEq_iff_dvd' (Nat.le_add_right x D),Nat.add_sub_cancel_left] at same
  have all := (exact_tail m k D 0).mpr same
  funext i
  rw [Readings,Readings,Nat.add_right_comm x D]
  exact (all (x+i) (Nat.zero_le _)).symm

theorem same_trace (m k x y : ℕ) :
    Readings m k x=Readings m k y ↔ x ≡ y [MOD period m k] := by
  constructor
  · intro eq
    exact (compare ..).mp (fun j _ => congrFun eq j)
  · intro e
    rcases le_total x y with l|l
    · exact from_order m k l e
    · exact (from_order m k l e.symm).symm

theorem all_future (m k x y : ℕ) :
    EqualThrough m k x y k ↔ Readings m k x=Readings m k y := by
  rw [compare,same_trace]

theorem too_short {k w : ℕ} (h : w<k) :
    EqualThrough 2 k 1 2 w ∧ Readings 2 k 1≠Readings 2 k 2 := by
  constructor
  · intro j l
    rw [saturated _ _ (by omega),saturated _ _ (by omega)]
    have a : 2∣2^(1+j) := dvd_pow_self _ (by omega)
    have b : 2∣2^(2+j) := dvd_pow_self _ (by omega)
    exact (Nat.modEq_zero_iff_dvd.mpr a).trans (Nat.modEq_zero_iff_dvd.mpr b).symm
  · intro eq
    have g := (same_trace ..).mp eq
    have u := (Nat.modEq_iff_dvd' (by decide : 1≤2)).mp g
    have z : 2∣period 2 k := by rw [period,ite_eq_right (by omega)];exact dvd_mul_right _ _
    exact (by decide : ¬2∣2-1) (dvd_trans z u)

theorem sharp_window (k w : ℕ) :
    (∀ m x y, EqualThrough m k x y w → Readings m k x=Readings m k y) ↔ k≤w := by
  constructor
  · intro works
    by_contra! h
    exact (too_short h).2 (works _ _ _ (too_short h).1)
  · exact fun le m x y seen => (all_future ..).mp (fun j l => seen j (l.trans_le le))

end Window.Periods
