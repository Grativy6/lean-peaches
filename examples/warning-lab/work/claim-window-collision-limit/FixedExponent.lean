import ActualDomain

namespace Window.FixedPair
open Window.PrimeBand Window.Turn Window.Address Window.K Window.Warning

def bill (b : ℕ) := defect (left b) (rightWord b)
def cut (p b : ℕ) := Nat.clog p (bill b+1)

theorem centered_real {x : ℤ} {b : ℕ}
    (h : Window.Turn.value x count16=left b) (f : Window.Turn.value x fit16=rightWord b) :
    ∃ n : ℕ, Late n 16 b ∧ shift 16 n=x := by
  obtain ⟨large,avoid⟩ := good_range h f
  have odd := proper_parity h
  let n := ((x+13)/2).toNat
  have c : shift 16 n=x := by unfold shift n;omega
  have a : atRow count16 n=left b := by rw [atRow,c,h]
  rw [count_eq,left] at a
  have eq := mul_left_cancel₀ (Window.Turn.norm_pos 16).ne' a
  refine ⟨n,⟨by unfold n;omega,by unfold n;omega,?_⟩,c⟩
  exact_mod_cast eq

theorem test (b : ℕ) : bill b=0 ↔ Late (direct b) 16 b := by
  rw [←one_candidate,bill,defect_iff]
  constructor
  · rintro ⟨x,h,f⟩
    obtain ⟨n,hit,_⟩ := centered_real h f
    exact ⟨n,hit⟩
  · rintro ⟨n,h⟩
    exact ⟨shift 16 n,supplied h⟩

theorem shows (b n q : ℕ) (seen : Seen q b n) : q∣bill b :=
  divides (a:=left b) (v:=rightWord b) seen

theorem large_enough {b q : ℕ} (large : bill b<q) :
    (∃ n, Seen q b n) ↔ ∃ n, Late n 16 b := by
  constructor
  · rintro ⟨n,e⟩
    have h := Nat.eq_zero_of_dvd_of_lt (shows _ _ _ e) large
    exact ⟨_,(test _).mp h⟩
  · rintro ⟨n,e⟩
    exact ⟨n,seen_hit e q⟩

theorem at_depth {p : ℕ} (big : 1<p) (b : ℕ) :
    (∃ n, Seen (p^cut p b) b n) ↔ ∃ n, Late n 16 b :=
  large_enough (Nat.le_pow_clog big (bill b+1))

theorem all_depths {p : ℕ} (big : 1<p) (b : ℕ) :
    (∀ d : ℕ, ∃ n, Seen (p^d) b n) ↔ ∃ n, Late n 16 b := by
  refine ⟨fun h => (at_depth big b).mp (h _),?_⟩
  rintro ⟨n,e⟩ d
  exact ⟨n,seen_hit e _⟩

theorem all_rows (n : ℕ) :
    Extra n 16 ↔ n=33 ∨ ∃ b, bill b=0 ∧ n=direct b := by
  constructor
  · intro hit
    by_cases h : n=33
    · exact .inl h
    obtain ⟨gt,b,eq⟩ := (power_iff _ _).mp hit
    have l : Late n 16 b := ⟨gt,h,eq⟩
    exact .inr ⟨b,(test b).mpr (by rwa [actual l]),(actual l).symm⟩
  · rintro (rfl|⟨b,eq,rfl⟩)
    · exact early_control.1
    · exact real_hit ((test _).mp eq)

theorem center_control : bill 32≠0 := by
  intro h
  have late := (test _).mp h
  have possible := alive (by decide : 0<17) late 1
  rw [early_control.2.2] at possible
  contradiction

end Window.FixedPair
