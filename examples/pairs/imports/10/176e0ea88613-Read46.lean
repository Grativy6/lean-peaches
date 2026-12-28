import AllEndings
import ShortBand
namespace Window.FalseRows
open Window.K Window.Warning
open Window.Missing Window.Samples

def cell (r v : ℕ) := (r,v) ∈ seeds46
def address (r x : ℕ) := r + 2^13*x
def valueAt (r x : ℕ) := ways (address r x) 46

variable {r v : ℕ}

theorem unpack (c : cell r v) : r<2^13 ∧ v≤16 ∧
    Stable 46 5 8 r v ∧ 2^v ∣ ways r 46 := by
  obtain ⟨a,h,b⟩ := valid_iff.mp (List.all_eq_true.mp verified46 (r,v) c)
  exact ⟨a,by have := h.1;omega,h,b⟩

theorem precision (c : cell r v) (x y j : ℕ) :
    valueAt r x%2^(v+j) = valueAt r y%2^(v+j) ↔ x%2^j=y%2^j :=
  (unpack c).2.2.1.precision (by decide) x y j

theorem reached (c : cell r v) (j : ℕ) :
    ∃ x, 2^(v+j) ∣ valueAt r x := by
  obtain ⟨_,_,st,good⟩ := unpack c
  exact ⟨reverseDigits 46 5 8 r v 0 j,
    Nat.modEq_zero_iff_dvd.mp (st.reach (by decide) _ _ (Nat.modEq_zero_iff_dvd.mpr good))⟩

theorem low (c : cell r v) (x : ℕ) :
    address r x % 2^13 = r := by
  rw [address,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (unpack c).1]

theorem decompose {n : ℕ} (same : n%2^13=r) :
    n = address r (n/2^13) := by
  rw [address,←same,Nat.mod_add_div]

theorem deep_cell (n : ℕ) (p : 2^16 ∣ ways n 46) :
    ∃ v, cell (n%2^13) v := by
  have mem : n%2^13 ∈ support 46 13 16 0 :=
    support_iff.mpr ⟨n,Nat.zero_le _,p,rfl⟩
  rw [width13 le_rfl,proj,List.mem_toFinset] at mem
  obtain ⟨⟨r,v⟩,h,e⟩ := List.mem_map.mp mem
  rw [←e,Nat.mod_eq_of_lt (unpack h).1]
  exact ⟨v,h⟩

theorem projected (s : ℕ) :
    s∈roster ↔ ∃ r v, cell r v ∧ r%512=s := by
  rw [←List.mem_toFinset,exact_roster.2.2,proj,List.mem_toFinset]
  constructor
  · intro h
    obtain ⟨⟨r,v⟩,m,e⟩ := List.mem_map.mp h
    exact ⟨r,v,m,e⟩
  · rintro ⟨r,v,p,e⟩
    exact List.mem_map.mpr ⟨(r,v),p,e⟩

theorem translated (c : cell r v) {n y : ℕ}
    (a : n%2^13=r) (b : y%2^13=r) (t : ℕ) :
    ways n 46%2^(v+t)=ways y 46%2^(v+t) ↔ n%2^(13+t)=y%2^(13+t) := by
  rw [Window.Address.divide_iff (a:=13) n y, and_iff_right (a.trans b.symm),
    ←precision c (n/2^13) (y/2^13) t]
  unfold valueAt
  rw [←decompose a,←decompose b]

theorem exists_exact (c : cell r v) (t : ℕ) :
    ∃ n, n%2^13=r ∧ ways n 46%2^(v+t+1)=2^(v+t) := by
  obtain ⟨_,_,st,good⟩ := unpack c
  have h : ways r 46 ≡ 2^(v+t) [MOD 2^v] :=
    (Nat.modEq_zero_iff_dvd.mpr good).trans
      (Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow 2 (by omega : v≤v+t))).symm
  let x := reverseDigits 46 5 8 r v (2^(v+t)) (t+1)
  refine ⟨address r x, low c x,?_⟩
  have e := st.reach (by decide) (2^(v+t)) (t+1) h
  rw [←Nat.add_assoc] at e
  have less : 2^(v+t) < 2^(v+t+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  exact Eq.trans (show ways (address r x) 46%2^(v+t+1) = 2^(v+t)%2^(v+t+1) from e)
    (Nat.mod_eq_of_lt less)

end Window.FalseRows
