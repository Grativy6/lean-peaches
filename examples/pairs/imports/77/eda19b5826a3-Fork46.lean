import Read46
namespace Window.FalseRows
open Window.K Window.Warning
open Window.Missing Window.Samples

-- A row with exactly d zeros has a one in place d+1 (one-based).
def exactAt (n d : ℕ) := ways n 46%2^(d+1) = 2^d
def openAt (n w : ℕ) := ∀ d N, family 46 w d N (n%2^w)

variable {r v n y t : ℕ}

theorem exact_div {d : ℕ} (h : exactAt n d) : 2^d ∣ ways n 46 := by
  rw [Nat.dvd_iff_mod_eq_zero,←Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_succ d)),
    show ways n 46%2^(d+1)=2^d from h,Nat.mod_self]

theorem strict {d : ℕ} (h : exactAt n d) (higher : 2^(d+1) ∣ ways n 46) : False :=
  (Nat.two_pow_pos d).ne' (h.symm.trans (Nat.mod_eq_zero_of_dvd higher))

theorem next (c : cell r v) (a : n%2^13=r) (h : exactAt n (v+t))
    (same : n%2^(13+t)=y%2^(13+t)) :
    exactAt y (v+t) ↔ n%2^(13+t+1)=y%2^(13+t+1) := by
  have b : y%2^13=r := (low_places (Nat.le_add_right _ _) same).symm.trans a
  have eq := translated c a b (t+1)
  rw [←Nat.add_assoc,←Nat.add_assoc] at eq
  unfold exactAt at h ⊢
  rw [←eq,h]
  exact eq_comm

theorem boundary (c : cell r v) (a : n%2^13=r) (h : exactAt n (v+t)) (w : ℕ) :
    openAt n w ↔ w≤13+t := by
  constructor
  · intro go
    by_contra! hi
    obtain ⟨z,_,deep,e⟩ := (family_iff (by decide : 0<46) _ _ _ _).mp (go (v+t+1) 0)
    exact strict ((next c a h (low_places hi.le e.symm)).mpr (low_places hi e.symm)) deep
  · intro lo d N
    apply (family_iff (by decide) _ _ _ _).mpr
    obtain ⟨x,p⟩ := reached c (t+d)
    have ad : 2^(v+t) ∣ ways (address r x) 46 :=
      dvd_trans (Nat.pow_dvd_pow 2 (by omega : v+t≤v+(t+d))) p
    have eq : n%2^(13+t)=address r x%2^(13+t) :=
      (translated c a (low c x) t).mp
        ((Nat.mod_eq_zero_of_dvd (exact_div h)).trans (Nat.mod_eq_zero_of_dvd ad).symm)
    exact ⟨_,Nat.zero_le _,dvd_trans (Nat.pow_dvd_pow 2 (by omega : d≤v+(t+d))) p,
      low_places lo eq.symm⟩

theorem later_false {d : ℕ} (h : exactAt n d) (q : exactAt y d) (l : n<y) (p : ℕ) :
    ways y 46 ≠ 2^p := by
  have positive := Window.K.positive n 46
  have old := Nat.le_of_dvd positive (exact_div h)
  have new := increases (by decide : 0<46) l
  change ways n 46 < ways y 46 at new
  intro e
  have small : d<p := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((old.trans_lt new).trans_eq e)
  exact strict q (e.symm ▸ Nat.pow_dvd_pow 2 small)

theorem freeze (c : cell r v) (a : n%2^13=r) (h : exactAt n (v+t))
    (l : n<y) (same : n%2^(13+t+1)=y%2^(13+t+1)) (p : ℕ) :
    ways y 46 ≠ 2^p :=
  later_false h ((next c a h (low_places (Nat.le_succ _) same)).mpr same) l p

-- At a sufficiently deep row the price can be read without a given seed.
theorem after_sixteen {d : ℕ} (size : 16≤d) (h : exactAt n d) :
    ∃ v, cell (n%2^13) v ∧ v≤d ∧ ∀ w, openAt n w ↔ w≤13+(d-v) := by
  have div := dvd_trans (Nat.pow_dvd_pow 2 size) (exact_div h)
  obtain ⟨v,c⟩ := deep_cell n div
  have le := (unpack c).2.1.trans size
  have x : exactAt n (v+(d-v)) := by rwa [Nat.add_sub_of_le le]
  exact ⟨v,c,le,boundary c rfl x⟩

theorem halfway_row : exactAt 93 92 := by
  have a : ways 93 46=2^92 := (odd_half 46).1
  rw [exactAt,a,Nat.mod_eq_of_lt (by decide)]

theorem cell93 : cell (93%2^13) 15 := by unfold cell;decide +kernel

theorem limit93 (w : ℕ) : openAt 93 w ↔ w≤90 :=
  boundary (t:=77) cell93 rfl halfway_row w

theorem lock93 {y : ℕ} (l : 93<y) (same : 93%2^91=y%2^91) (p : ℕ) :
    ways y 46 ≠ 2^p :=
  freeze (t:=77) cell93 rfl halfway_row l same p

end Window.FalseRows
