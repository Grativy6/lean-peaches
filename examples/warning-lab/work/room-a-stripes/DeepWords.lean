import DeepFork
import FirstFlip

noncomputable section
namespace Stripes.Deep
open Stripes.Continue Center Density Frequency Moments Polynomial

variable {x a n p d m N k y q u v : ℕ}

theorem trim {h : ℕ} (le : h ≤ q) (same : x%2^q=k%2^q) : x%2^h=k%2^h :=
  Nat.ModEq.of_dvd (pow_dvd_pow _ le) (show x ≡ k [MOD 2^q] from same)

theorem width_base (d m : ℕ) : d ≤ widthAt d m := Nat.le_add_right _ _

theorem width_next (d : ℕ) (pos : 1 ≤ m) :
    widthAt d (m+1)=widthAt d m+2 := by unfold widthAt;omega

theorem lift_word (t : Transfer x a n p d) (r : Reach d p m N)
    (pos : 1 ≤ m) (odd : Odd y) (low : test x a d p N m y 0) :
    ∃ u < 4, ∀ k, k%2^(widthAt d m)=x%2^(widthAt d m) →
      (test k a d p N m y 1 ↔ highBits k (widthAt d m)%2=u%2) ∧
      (test k a d p N m y 2 ↔ highBits k (widthAt d m)=u) := by
  obtain ⟨i,eq⟩ := odd
  have hy : y=1+2*i := by omega
  obtain ⟨z,_,rem,hit⟩ := t.lift r.cover r.short i (2*m)
  have yes : test z a d p N m y 2 := by
    rw [test,hy,show baseOrder d p+2*m+2=baseOrder d p+2+2*m by omega]
    exact hit
  have agree (k j : ℕ) (hk : k%2^d=x%2^d) (small : j ≤ 2) :
      test k a d p N m y j ↔ z%2^(widthAt d m+j)=k%2^(widthAt d m+j) := by
    have same := rem.trans hk.symm
    have cost := (t.move rem.symm).same_bits (fits t r.cover) r.short
      (show Odd y from ⟨i,eq⟩) same (2*(m-1)+j)
    rw [← Nat.add_assoc d,← widthAt,
      show baseOrder d p+2+(2*(m-1)+j)=baseOrder d p+2*m+j by omega] at cost
    rw [← cost]
    have good : test z a d p N m y j := yes.of_le (by omega)
    exact ⟨fun h => h.sub good,fun h => by simpa [test] using h.add good⟩
  have fixed := (agree x 0 rfl (by decide)).mp low
  rw [Nat.add_zero] at fixed
  refine ⟨highBits z (widthAt d m),Nat.mod_lt _ (by decide),fun k hk => ?_⟩
  have w := fixed.trans hk.symm
  have pre := trim (width_base d m) hk
  rw [agree k 1 pre (by decide),agree k 2 pre (by decide),digit_agree w,digit_agree w,
    low_bits,low_bits]
  exact ⟨eq_comm,eq_comm⟩

/-- A live disk with all allowances in the indicated low-bit class. -/
def Band (x a n p d m y : ℕ) :=
  ∀ k, k%2^(widthAt d m)=x%2^(widthAt d m) → Live k a n p d m y

theorem initial (t : Transfer x a n p d) : Band x a n p d 1 1 := by
  intro k hk
  have tk := t.move (trim (width_base d 1) hk.symm)
  exact ⟨tk,by decide,by decide,by simpa [indexAt,addr] using tk.triple⟩

def pairAt (k a d m y : ℕ) :=
  (indexAt k a d (m+1) y,indexAt k a d (m+1) (y+2^m))

structure Rule (x a d m y u v : ℕ) : Prop where
  small : u < 4
  short : v < 4
  rule : ∀ k, k%2^(widthAt d m)=x%2^(widthAt d m) →
    pairAt k a d m y=outcome u v (highBits k (widthAt d m))

theorem Band.rule (b : Band x a n p d m y) (r : Reach d p (m+1) N) :
    ∃ u v, Rule x a d m y u v := by
  have now := b x rfl
  have earlier := r.earlier (Nat.le_succ _)
  have min := now.minimum earlier
  obtain ⟨u,lt,left⟩ := lift_word now.root earlier now.pos now.odd min.1
  obtain ⟨v,gt,right⟩ := lift_word now.root earlier now.pos (odd_right now.odd now.pos) min.2
  refine ⟨u,v,lt,gt,fun k hk => ?_⟩
  obtain ⟨l,h,row⟩ := (b k hk).decision r
  exact decode l h row (left k hk).1 (right k hk).1 (left k hk).2 (right k hk).2

end Stripes.Deep
