import LongLife
namespace Window.Address
open Window.K Window.Warning Window.Samples

-- The target is the ENTIRE address with all L+a places.
-- No assumption that the record is injective on the unrestricted grid.
def Clear (m a t d L N : ℕ) :=
  ∀ i j, N ≤ i → N≤j → 2^d ∣ ways i (2*m) → 2^d ∣ ways j (2*m) →
    seen m t L i=seen m t L j → i%2^(a+L)=j%2^(a+L)

def Decoder (m a t d L N : ℕ) :=
  ∃ read : ℕ → ℕ, ∀ n, N≤n → 2^d ∣ ways n (2*m) →
    read (seen m t L n)=n%2^(a+L)

variable {m a t q c d u L N : ℕ}

theorem decoder_clear (ok : Decoder m a t d L N) : Clear m a t d L N := by
  obtain ⟨f,h⟩ := ok
  intro i j x y s r eq
  rw [←h i x s,←h j y r,eq]

theorem increases (law : Resolves m a t)
    (h : Clear m a t c u N) (more : c≤d) (long : u≤L) :
    Clear m a t d L N := by
  intro i j lo hi x y e
  have z := h i j lo hi (dvd_trans (Nat.pow_dvd_pow _ more) x)
    (dvd_trans (Nat.pow_dvd_pow _ more) y) (descend e long)
  exact (together law _ _ _).mpr ⟨clip z (by omega),e⟩

-- If two distinguishable branches survive a full period with a common
-- observation, every extension of that observation is possible on both.
theorem continuation (law : Resolves m a t) (hi : 2*m < 2*2^q)
    (scale : q+d≤a+u) (long : u≤L) {r w : ℕ}
    (regular : 2^d ∣ ways r (2*m)) (fit : w<2^L) (same : w%2^u=seen m t u r)
    (N : ℕ) :
    ∃ y, N≤y ∧ 2^d ∣ ways y (2*m) ∧ y%2^(a+u)=r%2^(a+u) ∧ seen m t L y=w := by
  obtain ⟨x,⟨_,b,rwrd⟩,_⟩ := original law _ w (Nat.mod_lt r (Nat.two_pow_pos a)) fit
  have eq : x%2^(a+u)=r%2^(a+u) := by
    apply (together law u x r).mpr
    refine ⟨b,?_⟩
    have e := congrArg (· % 2^u) rwrd
    rw [same] at e
    simpa only [seen,shorter _ long] using e
  have ok := (fixed_count hi (clip eq scale)).mpr regular
  obtain ⟨y,lt,z,h⟩ := arbitrarily_large (l:=a+L) hi ok N
  exact ⟨y,lt,h,(clip z (by omega : a+u≤a+L)).trans eq,(digit_address law z).trans rwrd⟩

theorem period_ceiling (law : Resolves m a t) (hi : 2*m < 2*2^q)
    (scale : q+d≤a+u) (long : u≤L) (N : ℕ) :
    Clear m a t d L N ↔ Clear m a t d u 0 := by
  constructor
  · intro read i j _ _ x y eq
    let w := seen m t u i
    have bound : w<2^L := (below _ _).trans_le (Nat.pow_le_pow_right (by decide) long)
    have keep : w%2^u=seen m t u i := Nat.mod_eq_of_lt (below _ _)
    obtain ⟨v,lv,pv,ev,cv⟩ := continuation law hi scale long x bound keep N
    obtain ⟨r,lr,pr,er,cr⟩ := continuation law hi scale long y bound (keep.trans eq) N
    have z := read v r lv lr pv pr (cv.trans cr.symm)
    exact ev.symm.trans ((clip z (by omega : a+u≤a+L)).trans er)
  · intro h i j _ _ x y e
    exact increases law h le_rfl long _ _ (Nat.zero_le i) (Nat.zero_le j) x y e

theorem ceiling_fails (law : Resolves m a t) (hi : 2*m < 2*2^q)
    (scale : q+c≤a+u) (short : d≤c)
    (collision : ¬Clear m a t c u 0) (L N : ℕ) :
    ¬Clear m a t d L N := by
  intro f
  have target := increases law f short (le_max_left L u)
  exact collision ((period_ceiling law hi scale (le_max_right _ _) _).mp target)

end Window.Address
