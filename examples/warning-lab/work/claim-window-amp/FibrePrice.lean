import CountHandoff

namespace Window.Amp
open Window.K

-- First allowed representative with the same remainder as x.
def start (k n a x : ℕ) :=
  top k n+1 + (x-(top k n+1))%spacing k n a

def options (k n a x : ℕ) :=
  (top k n+width k n-start k n a x)/spacing k n a + 1

-- Ranking uses only a known interval and this representative.
def atRank (k n a x i : ℕ) := start k n a x + i*spacing k n a

theorem start_limits {k n x : ℕ} (lo : k<n) (h : Near k n x) (a : ℕ) :
    top k n<start k n a x ∧ start k n a x≤x ∧
    start k n a x≤top k n+spacing k n a ∧
    start k n a x ≡ x [MOD spacing k n a] := by
  have p := spacing_pos lo a
  have l : top k n+1 ≤ x := h.1
  let t := top k n+1
  have u := Nat.mod_lt (x-t) p
  have v := Nat.mod_le (x-t) (spacing k n a)
  have c := (Nat.mod_modEq (x-t) (spacing k n a)).add_left t
  rw [Nat.add_sub_of_le l] at c
  unfold start
  unfold t at *
  exact ⟨by omega,by omega,by omega,c⟩

theorem first_rank {k n x y : ℕ} (lo : k<n) (h : Near k n x) (l : Near k n y)
    {a : ℕ} (same : y ≡ x [MOD spacing k n a]) :
    start k n a x ≤ y := by
  obtain ⟨_,_,u,s⟩ := start_limits lo h a
  exact (s.trans same.symm).le_of_lt_add (by have := l.1;omega)

theorem ranks {k n x : ℕ} (hk : 0<k) (far : 2*k≤n) (h : Near k n x) (a y : ℕ) :
    (Near k n y ∧ receipt k n a y=receipt k n a x) ↔
      ∃ i < options k n a x, atRank k n a x i=y := by
  have lo : k<n := by omega
  obtain ⟨low,mid,_,c⟩ := start_limits lo h a
  have p := spacing_pos lo a
  have topend := mid.trans ((width_rule hk far _).mp h).2
  rw [read_iff]
  constructor
  · rintro ⟨l,s⟩
    have q := first_rank lo h l s
    obtain ⟨i,e⟩ := (Nat.modEq_iff_dvd' q).mp (c.trans s.symm)
    rw [mul_comm] at e
    have u := ((width_rule hk far _).mp l).2
    exact ⟨i,Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le p).mpr (by omega)),by unfold atRank;omega⟩
  · rintro ⟨i,l,rfl⟩
    have b := (Nat.le_div_iff_mul_le p).mp (Nat.le_of_lt_succ l)
    rw [width_rule hk far,atRank]
    exact ⟨⟨by omega,by omega⟩,Nat.ModEq.trans (Nat.add_mul_mod_self_right _ _ _) c⟩

theorem rank_injective {k n : ℕ} (lo : k<n) (a x : ℕ) :
    Function.Injective (atRank k n a x) := by
  intro i j e
  exact Nat.eq_of_mul_eq_mul_right (spacing_pos lo a) (Nat.add_left_cancel e)

theorem actual_states {k n : ℕ} (hk : 0<k) (far : 2*k≤n) (a : ℕ) :
    let f := atRank k n a (ways n k)
    let r := options k n a (ways n k)
    (∀ y, Near k n y ∧ Agrees k n y a ↔ ∃ i<r, f i=y) ∧ Function.Injective f := by
  refine ⟨fun y => ?_,rank_injective (by omega) _ _⟩
  rw [check_iff (by omega : k≤n)]
  exact ranks hk far (true_near n k hk far) a y

theorem options_close {k n x : ℕ} (hk : 0<k) (far : 2*k≤n) (h : Near k n x) (a : ℕ) :
    options k n a x ≤ states k n a ∧ states k n a ≤ options k n a x + 1 := by
  obtain ⟨l,m,u,_⟩ := start_limits (by omega : k<n) h a
  have p := spacing_pos (by omega : k<n) a
  have t := m.trans ((width_rule hk far _).mp h).2
  unfold options states
  rw [Nat.add_le_add_iff_right,Nat.add_le_add_iff_right]
  refine ⟨Nat.div_le_div_right (by omega),?_⟩
  rw [Nat.div_le_iff_le_mul p,Nat.succ_mul]
  have rem := Nat.div_add_mod (top k n+width k n-start k n a x) (spacing k n a)
  rw [mul_comm] at rem
  have := Nat.mod_lt (top k n+width k n-start k n a x) p
  omega

end Window.Amp
