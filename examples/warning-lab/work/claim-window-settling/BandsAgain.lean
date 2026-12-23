import Search
import Twelfth
import Transfer

namespace Window.Settling
open Window.K Window.Warning Window.Census Window.Cover Window.Block Finset

-- One binary ending contributes 2^(period depth - ending depth).
-- If all the endings together account for at most c positions, no one
-- ending can be shorter than this many digits.
def depthNeeded (k b c : ℕ) := k.log2+b-c.log2
def span (k b c : ℕ) := 2^depthNeeded k b c

theorem long_end {k b y c : ℕ} {a : End} (ha : a ∈ atlas k b y)
    (cap : (rows k b y).card ≤ c) : depthNeeded k b c ≤ a.1 := by
  classical
  have le : 2^(k.log2+b-a.1) ≤ c := by
    rw [←leaf_size k b y ha]
    exact (card_filter_le _ _).trans cap
  have pos := (Nat.two_pow_pos _).trans_le le
  have est := (Nat.le_log2 (Nat.ne_of_gt pos)).mpr le
  rw [depthNeeded]
  omega

theorem one_per_end {k b y c u : ℕ} {a : End} (ha : a ∈ atlas k b y)
    (cap : (rows k b y).card ≤ c)
    {n r : ℕ} (hn : u ≤ n ∧ n < u+span k b c) (hr : u ≤ r ∧ r < u+span k b c)
    (fn : Fits a n) (fr : Fits a r) : n = r := by
  have same : n ≡ r [MOD 2^a.1] := Eq.trans fn (Eq.symm fr)
  have small := same.of_dvd (Nat.pow_dvd_pow 2 (long_end ha cap))
  have h : n-u ≡ r-u [MOD span k b c] := by
    apply Nat.ModEq.add_left_cancel' u
    rwa [Nat.add_sub_of_le hn.1,Nat.add_sub_of_le hr.1]
  have eq := h.eq_of_lt_of_lt (by omega) (by omega)
  omega

theorem at_most_k {k b y c u : ℕ} (hk : 0<k) (cap : (rows k b y).card ≤ c)
    (s : Finset ℕ) (members : ∀ n ∈ s, (u ≤ n ∧ n < u+span k b c) ∧ Slice k b y n) :
    s.card ≤ k := by
  have sel (n : ℕ) : ∃ a : End, n ∈ s → a ∈ atlas k b y ∧ Fits a n := by
    by_cases hn : n ∈ s
    · obtain ⟨a,ok,fit⟩ := (atlas_exact _ _ _ hk n).mp (members n hn).2
      exact ⟨a,fun _ => ⟨ok,fit⟩⟩
    · exact ⟨(0,0),fun e => (hn e).elim⟩
  choose pick h using sel
  apply le_trans _ (atlas_bound k b y hk)
  apply Finset.card_le_card_of_injOn pick (fun n hn => (h n hn).1)
  intro n hn r hr e
  exact one_per_end (h n hn).1 cap (members n hn).1 (members r hr).1
      (h n hn).2 (by rw [e];exact (h r hr).2)

def target (k u : ℕ) := width (ways u k)

theorem band_limit {k u b c : ℕ} (hk : 0<k) (enough : b ≤ target k u)
    (cap : (rows k b 0).card ≤ c) (s : Finset ℕ)
    (members : ∀ n ∈ s, u ≤ n ∧ n < u+span k b c ∧ Extra n k) :
    s.card ≤ k := by
  apply at_most_k (u:=u) hk cap
  intro n hn
  obtain ⟨le,lt,h⟩ := members _ hn
  obtain ⟨_,d,e⟩ := (power_iff _ _).mp h
  have l := ways_mono_runs k u n le
  rw [e] at l
  have eq := Nat.pow_dvd_pow 2 (enough.trans ((width_iff _ _).mpr l))
  exact ⟨⟨le,lt⟩,by rw [Slice,e];exact (Nat.modEq_zero_iff_dvd.mpr eq).symm⟩

theorem permanent_band {k u b c J : ℕ} (hk : 0<k) (proof : Settled k J c)
    (low : J ≤ b) (enough : b ≤ target k u) (s : Finset ℕ)
    (members : ∀ n ∈ s, u ≤ n ∧ n < u+span k b c ∧ Extra n k) : s.card ≤ k :=
  band_limit hk enough (proof.2.1 _ low _ (dvd_zero _)).le s members

theorem eighteen_band (u b : ℕ) (low : 10 ≤ b) (enough : b ≤ target 18 u) (s : Finset ℕ)
    (members : ∀ n ∈ s, u ≤ n ∧ n < u+2^(b-3) ∧ Extra n 18) : s.card ≤ 18 := by
  apply permanent_band (by decide) settled18 low enough s
  rw [span,depthNeeded,show (18:ℕ).log2=4 by decide,show (168:ℕ).log2=7 by decide,
    show 4+b-7=b-3 by omega]
  exact members

theorem fixed_band {k B c u b : ℕ} (hk : 0<k) (ok : forest k B 0 = some c)
    (low : B ≤ b) (enough : b ≤ target k u) (s : Finset ℕ)
    (members : ∀ n ∈ s, u ≤ n ∧ n < u+span k b c ∧ Extra n k) : s.card ≤ k :=
  band_limit hk enough (whole ok _ _ low (Nat.ModEq.refl 0)).le s members

theorem eighteen_length (u : ℕ) : ways u 18 ≤ 8*2^(target 18 u-3) := by
  apply le_trans ((width_iff (ways u 18) _).mp (Nat.le_refl (target 18 u)))
  rw [show 8=(2:ℕ)^3 by decide,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem within_all (k u : ℕ) (hk : 0<k) (s : Finset ℕ)
    (members : ∀ n ∈ s, u ≤ n ∧ n < u+span k (target k u) (now k (target k u) 0) ∧
      Extra n k) : s.card ≤ k :=
  band_limit hk le_rfl (now_exact k (target k u) 0).symm.le s members

end Window.Settling
