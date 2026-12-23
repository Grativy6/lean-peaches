import Ordered
import Inverse

namespace Window.Narrow
open Window.K Window.Warning Finset

theorem initial {k x : ℕ} (le : x≤k) : zeros k x=x := by
  have h := depth k x
  rw [saturated _ _ le] at h
  have a := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp h.1
  exact le_antisymm a (le_of_not_gt fun e => h.2 (Nat.pow_dvd_pow _ e))

-- Once the first half of the saturated prefix covers a complete layer,
-- no disk in that layer can yet be closed.
theorem early {k d : ℕ} (cover : 2^(d+1)≤k) :
    (active k d).length=2^d := by
  have hk := (Nat.two_pow_pos _).trans_le cover
  apply le_antisymm ((narrow hk d).trans (min_le_right _ _))
  rw [←card_range (2^d),←List.toFinset_card_of_nodup (distinct hk d)]
  apply card_le_card
  intro r a
  have h := mem_range.mp a
  rw [pow_succ] at cover
  apply List.mem_toFinset.mpr
  rw [active_iff hk,←test_exact h,open_iff]
  refine ⟨0,hk,?_⟩
  rw [Nat.mul_one,initial (by omega : r+2^d≤k),initial (by omega : r≤k)]
  omega

theorem flip (m s r : ℕ) (div : 2^s ∣ ways r (2^m)) :
    zeros (2^m) (r+2^(m+s)) ≠ zeros (2^m) r := by
  intro eq
  have h := depth (2^m) (r+2^(m+s))
  rw [eq] at h
  have u := (residue h).trans (residue (depth (2^m) r)).symm
  have t := Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 (Nat.succ_le_succ (under_iff.mpr div)))
    (show ways (r+2^(m+s)) (2^m) ≡ ways r (2^m) [MOD 2^(zeros (2^m) r+1)] from u)
  have jump := Lift.pulse r (2^m) m s (by have := Nat.two_pow_pos m;omega)
  simp only [Lift.response,le_refl,ite_true,Nat.sub_self,zero_limit,Nat.mul_one] at jump
  have bad : ways r (2^m)+2^s ≡ ways r (2^m)+0 [MOD 2^(s+1)] :=
    jump.symm.trans (show _=_ from t)
  have no := Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.refl _).add_left_cancel bad)
  have := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<2)).mp no
  omega

def lifted (m s i : ℕ) := Lift.rebuild m s i 0

theorem lifted_id {m s i : ℕ} (hi : i<2^m) : lifted m s i%2^m=i := by
  rw [lifted,Lift.rebuild,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]

theorem lifted_lt {m s i : ℕ} (hi : i<2^m) : lifted m s i < 2^(m+s) := by
  have h := Nat.mul_le_mul_left (2^m)
    (Nat.succ_le_of_lt (Lift.inverse_range m (2^m) i 0 s))
  rw [Nat.mul_succ] at h
  rw [lifted,Lift.rebuild,pow_add]
  omega

theorem lifted_zero {m s i : ℕ} (hi : i<2^m) :
    2^s ∣ ways (lifted m s i) (2^m) := by
  apply Nat.modEq_zero_iff_dvd.mp
  exact (Lift.rebuild_spec m s _ 0).mpr (by
    rw [Nat.mod_eq_of_lt (lifted_lt hi),lifted_id hi];rfl)

theorem lifted_active {m s i : ℕ} (hi : i<2^m) :
    lifted m s i ∈ active (2^m) (m+s) := by
  rw [active_iff (Nat.two_pow_pos _),←test_exact (lifted_lt hi),open_iff]
  refine ⟨0,Nat.two_pow_pos _,?_⟩
  rw [Nat.mul_one]
  exact flip _ _ _ (lifted_zero hi)

theorem lifted_unique (m s : ℕ) : Set.InjOn (lifted m s) ↑(range (2^m)) := by
  intro a ma b mb eq
  rw [←lifted_id (s:=s) (mem_range.mp ma),eq,lifted_id (mem_range.mp mb)]

theorem exact_set (m s : ℕ) :
    (active (2^m) (m+s)).toFinset = (range (2^m)).image (lifted m s) := by
  symm
  apply eq_of_subset_of_card_le
  · intro r a
    obtain ⟨i,b,rfl⟩ := mem_image.mp a
    exact List.mem_toFinset.mpr (lifted_active (mem_range.mp b))
  · rw [card_image_of_injOn (lifted_unique m s),card_range,List.toFinset_card_of_nodup (distinct (Nat.two_pow_pos _) _)]
    exact (narrow (Nat.two_pow_pos m) _).trans (min_le_left _ _)

-- At a power-of-two allowance the first two observations actually
-- suffice. The same proposed shortcut already fails at three swaps.
theorem two_enough (m d r : ℕ) (sm : r<2^d) :
    Mixed (2^m) d r ↔ zeros (2^m) (r+2^d) ≠ zeros (2^m) r := by
  constructor
  · intro h
    rcases lt_or_ge d m with l|l
    · have a := Nat.pow_le_pow_right (by decide : 0<2) l
      rw [pow_succ] at a
      rw [initial (by omega : r+2^d≤2^m),initial (by omega : r≤2^m)]
      omega
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le l
    have mem := List.mem_toFinset.mpr ((active_iff (Nat.two_pow_pos m) _ _).mpr h)
    rw [exact_set] at mem
    obtain ⟨i,b,rfl⟩ := mem_image.mp mem
    exact flip _ _ _ (lifted_zero (mem_range.mp b))
  · intro ne
    rw [←test_exact sm,open_iff]
    exact ⟨0,Nat.two_pow_pos _,by simpa using ne⟩

theorem tight (m d : ℕ) :
    (active (2^m) d).length = min (2^m) (2^d) := by
  rcases lt_or_ge d m with l|l
  · rw [min_eq_right (Nat.pow_le_pow_right (by decide) l.le)]
    exact early (Nat.pow_le_pow_right (by decide) l)
  rw [min_eq_left (Nat.pow_le_pow_right (by decide) l)]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [←List.toFinset_card_of_nodup (distinct (Nat.two_pow_pos m) _),exact_set]
  rw [card_image_of_injOn (lifted_unique m s),card_range]

theorem exact_work (m d : ℕ) (le : d≤m) :
    work (2^m) d+1=2^d := by
  induction d with
  | zero => simp [work]
  | succ d ih =>
    have h := ih (by omega)
    rw [work,tight,min_eq_right (Nat.pow_le_pow_right (by decide) (by omega : d≤m)),pow_succ]
    omega

-- The uniform cache really spends the refined upper budget at dyadic k.
-- A specialized reader can use two_enough to spend less.
theorem price_attained (m e : ℕ) :
    (ledger (2^m) (m+e)).length = (2^m+1)*(2^m+2^m*e) := by
  rw [exact_queries]
  congr 1
  induction e with
  | zero => simpa using exact_work m m (by omega)
  | succ e ih =>
    rw [←add_assoc,work,tight,min_eq_left (Nat.pow_le_pow_right (by decide) (by omega : m≤m+e)),
      Nat.mul_succ]
    omega

end Window.Narrow
