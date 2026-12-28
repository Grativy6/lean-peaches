import WidthPrice
import OneExtra

namespace SplitTicket
open Window.Prefix Window.K Window.Meters Window.Warning
set_option maxHeartbeats 5000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 8192

def offered (Q n h d : ℕ) :=
  Fits Q 16 n 4200 ∧ 16<n ∧ h≤4200 ∧ target < ways n 16 ∧
    ways n 16 < roof h ∧ ways n 16 % 2^d = target % 2^d
def accepts (Q w : ℕ) := ∀ h d, h+d≤w → ∃ n, offered Q n h d

theorem same {n h d : ℕ} (small : d≤4200) : offered 82 n h d ↔ reads n h d := by
  have zero : target%2^d=0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow _ small)
  unfold offered reads low
  rw [zero]
  exact ⟨fun ⟨a,_,b,c,t,e⟩ => ⟨⟨a,c,e⟩,b,t⟩,fun ⟨⟨a,c,e⟩,b,t⟩ =>
    ⟨a,floor_edge.1.trans_le (at_edge c),b,c,t,e⟩⟩

theorem original_splits : accepts 82 166 := by
  intro h d le
  obtain ⟨n,k,e⟩ := all_splits h d le
  exact ⟨n,(same (by omega)).mpr ((echo_iff (by omega)).mp ⟨k,e⟩)⟩

theorem price_at (Q : ℕ) : accepts Q 166 ↔ Q<83 := by
  constructor
  · intro ok
    obtain ⟨n,h,_⟩ := ok 83 83 (by decide)
    exact at4200.mp (row_exists h)
  · intro lt h d le
    obtain ⟨n,a,b⟩ := original_splits h d le
    exact ⟨n,fits_mono a (by omega),b⟩

theorem all_cost (w : ℕ) : accepts 82 w ↔ w≤184 := by
  constructor
  · intro ok
    by_contra! large
    obtain ⟨n,e⟩ := ok 164 21 (by omega)
    have h := ((quote_row (d:=21) (by decide)).2.2 164).mp
      ⟨n,(same (by decide : 21≤4200)).mp e⟩
    exact (by decide +kernel : ¬164≤best 21) h
  intro lt h d le
  obtain ⟨n,a⟩ := (sharp _).mpr lt h d le
  exact ⟨n,(same (by omega)).mpr a⟩

theorem one_sample (d : ℕ) (cap : d≤166) :
    reads picked (166-d) d ↔ 76≤d ∧ d≤84 := by
  have fixed := fixed_row d (List.mem_range.mpr (by omega))
  rw [←fixed,←echo_iff (by omega)]
  have z : 2^4200 % 2^d=0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow _ (by omega))
  obtain ⟨lo,_,above,h,_,_,off⟩ := fooled
  exact ⟨fun ⟨_,_,_,_,_,high,t,_⟩ =>
    ⟨high,(show ways picked 16%2^d=2^4200%2^d from t).trans z⟩,
    fun ⟨a,b⟩ => ⟨same_primes,lo,by omega,above,h,a,b.trans z.symm,off⟩⟩

theorem last_split : reads (atRow 184) 0 185 := by
  have h := restrict (quote_row (d:=184) (by decide)).1
    (show 0≤best 184 by omega) (le_refl _)
  refine ⟨⟨h.1.1,h.1.2.1,?_⟩,h.2⟩
  rw [←countAt_eq]
  decide +kernel

theorem fails (d : ℕ) (cap : d≤185) :
    (¬ ∃ n, reads n (185-d) d) ↔ d=21 ∨ d=117 := by
  by_cases e : d=185
  · subst d
    exact ⟨fun h => (h ⟨_,last_split⟩).elim,fun h => by omega⟩
  have T : ∀ i ∈ List.range 185, (best i < 185-i ↔ i=21 ∨ i=117) := by decide +kernel
  rw [(quote_row (by omega : d≤184)).2.2,not_le]
  exact T d (List.mem_range.mpr (by omega))

theorem range_one {n i j : ℕ} (a : i ≤ 166) (b : j ≤ 166)
    (x : reads n (166-i) i) (y : reads n (166-j) j) : j ≤ i + 32 := by
  have := span n (166-i) j b ⟨y.1,x.2⟩
  omega

theorem thirty_three {d : ℕ} (lo : 72≤d) (hi : d≤104) :
    reads (atRow 104) (166-d) d := restrict longest (by omega) hi

end SplitTicket
