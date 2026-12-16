import Address

/-! Three meanings of a successful address in the same Pascal row.
The recipient gets one absolute index, before taking the reading. -/
namespace PrimeWorkshop.Column
open Handle

def hit (x : Case) (i : ℕ) :=
  0 < i ∧ i < x.n ∧ x.p ∣ reading x.n x.g i

def raw (x : Case) (i : ℕ) :=
  0 < i ∧ i < x.n ∧ reading x.n x.g i = x.p

def gain (x : Case) (i : ℕ) :=
  0 < i ∧ i < x.n ∧ jump x.n x.g (i-1) = x.p

def clear (x : Case) := prior x = 1

/-- A finite menu of absolute column numbers. The selector may see
the entire case. The recipient can only choose the signaled address. -/
def covers (rule : Case → ℕ → Prop) (N : ℕ) (menu : Finset ℕ) :=
  ∀ x : Case, ask x ≤ N → clear x → ∃ i ∈ menu, rule x i

def price (rule : Case → ℕ → Prop) (N b : ℕ) :=
  ∃ menu : Finset ℕ, menu.card ≤ b ∧ covers rule N menu

variable {x : Case} {i : ℕ}

theorem band : hit x i ↔ ask x ≤ i ∧ i < x.p := by
  have h := x.ok.2
  have top : x.n < x.p+x.p := by omega
  unfold hit ask gap reading
  constructor
  · rintro ⟨_,le,y⟩
    exact (Frontier.window x.ok.1 h.1 top le.le).mp (y.trans (Nat.gcd_dvd_right ..))
  rintro ⟨lo,hi⟩
  exact ⟨by omega,by omega,Nat.dvd_gcd x.hit
    ((Frontier.window x.ok.1 h.1 top (by omega : i ≤ x.n)).mpr ⟨lo,hi⟩)⟩

theorem exact_hit (h : raw x i) : hit x i := ⟨h.1,h.2.1,dvd_of_eq h.2.2.symm⟩

theorem first_raw (h : clear x) : raw x (ask x) :=
  (first_clean x.ok x.hit h).1

/-- Changing the success test to the gain forces the first address. -/
theorem gain_iff : gain x i ↔ i = ask x := by
  have pr := x.ok.1
  have h := x.ok.2
  constructor
  · rintro ⟨lo,hi,eq⟩
    have dv : x.p ∣ x.n-(i-1) := eq ▸ (show jump x.n x.g (i-1) ∣ x.n-(i-1)
      from (neighbors x.g (by omega : i-1 < x.n)).1)
    obtain ⟨t,ht⟩ := dv
    have pos : 0 < t := Nat.pos_of_ne_zero (by rintro rfl;simp at ht;omega)
    have one : t = 1 := by
      by_contra ne
      have := Nat.mul_le_mul_left x.p (show 2 ≤ t by omega)
      omega
    subst t
    rw [mul_one] at ht
    unfold ask gap
    omega
  rintro rfl
  exact ⟨(query_first x).1.1,(query_first x).1.2.1,by
    rw [ask,Nat.add_sub_cancel];exact recover x.ok x.hit⟩

theorem middle (x : Case) : hit x (x.n/2) := by
  rw [band,ask,gap]
  have := x.ok.2
  omega

theorem mirror (x : Case) : hit x (x.p-1) := by
  rw [band,ask,gap]
  have := x.ok.2
  omega

end PrimeWorkshop.Column
