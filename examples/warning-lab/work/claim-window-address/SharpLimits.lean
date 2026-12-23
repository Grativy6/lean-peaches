import Badges
import PriceTables
namespace Window.Address
open Window.K Window.Warning

variable {m a t u c s e f x y L N d q : ℕ}

theorem shortage (law : Resolves m a t) (hi : 2*m < 2*2^q)
    (sz : a+u≤q+s) (l : Regular (2*m) q s e x) (r : Regular (2*m) q s f y)
    (cl : e≤s) (cr : f≤s)
    (diff : x%2^a≠y%2^a) (same : seen m t u x = seen m t u y)
    (d N : ℕ) : ¬ Clear m a t d u N := by
  intro ok
  obtain ⟨i,li,si,ci⟩ := any_precision hi cl l d N
  obtain ⟨j,lj,sj,cj⟩ := any_precision hi cr r d N
  have ei := digit_address law (clip si sz)
  have ej := digit_address law (clip sj sz)
  have h := ok i j li lj ci cj (ei.trans (same.trans ej.symm))
  have out := clip h (by omega : a≤a+u)
  have px := clip si (by omega : a≤q+s)
  have py := clip sj (by omega : a≤q+s)
  exact diff (px.symm.trans (out.trans py))

theorem last16 (d N : ℕ) : ¬Clear 8 3 30 d 7 N :=
  shortage resolves16 (by decide : 2*8<2*2^4) (by decide : 3+7≤4+6)
    r8 r10 (by decide) (by decide) (by decide) (pair16.1.trans pair16.2.1.symm) d N

theorem last20 (d N : ℕ) : ¬Clear 10 1 27 d 6 N :=
  shortage resolves20 (by decide : 2*10<2*2^4) (by decide : 1+6≤4+3)
    r13 r20 (by decide) (by decide) (by decide) (pair20.1.trans pair20.2.1.symm) d N

-- Use the small table only to recover the missing branch label.
-- Recover every remaining row digit with the same incremental decoder.
def restore (m a t u : ℕ) (read : ℕ → Option ℕ) (L w : ℕ) :=
  recover m a t ((read (w%2^u)).getD 0) w L

theorem read_more {read : ℕ → Option ℕ} (law : Resolves m a t)
    (r : Reads m a t c u read) (depth : c≤d) (long : u≤L)
    {n : ℕ} (ok : 2^d ∣ ways n (2*m)) :
    restore m a t u read L (seen m t L n)=n%2^(a+L) := by
  have p := r n (dvd_trans (Nat.pow_dvd_pow _ depth) ok)
  have e : seen m t L n%2^u=seen m t u n := shorter _ long
  rw [restore,e,p]
  exact decode law _ _

theorem limits16 (d L N : ℕ) : Decoder 8 3 30 d L N ↔ 7≤d ∧ 8≤L := by
  constructor
  · intro h
    have p := decoder_clear h
    exact ⟨le_of_not_gt fun short =>
      ceiling_fails resolves16 (by decide : 2*8<2*2^4) (by decide : 4+6≤3+7)
        (by omega) missing16 L N p,
      le_of_not_gt fun short => last16 d N (increases resolves16 p le_rfl (by omega))⟩
  · rintro ⟨a,b⟩
    exact ⟨_,fun _ _ h => read_more resolves16 reduce16 a b h⟩

theorem limits20 (d L N : ℕ) : Decoder 10 1 27 d L N ↔ 6≤d ∧ 7≤L := by
  constructor
  · intro h
    have p := decoder_clear h
    exact ⟨le_of_not_gt fun short =>
      ceiling_fails resolves20 (by decide : 2*10<2*2^4) (by decide : 4+5≤1+8)
        (by omega) missing20 L N p,
      le_of_not_gt fun short => last20 d N (increases resolves20 p le_rfl (by omega))⟩
  · rintro ⟨a,b⟩
    exact ⟨_,fun _ _ h => read_more resolves20 reduce20 a b h⟩

theorem limits_odd (odd : m%2=1) (d L N : ℕ) :
    Decoder m 0 (Window.Scale.free m) d L N := by
  refine ⟨fun w => recover m 0 (Window.Scale.free m) 0 w L,?_⟩
  intro n _ _
  simpa [Nat.mod_one] using decode (odd_all odd) n L

end Window.Address
