import AddressBlock

noncomputable section
namespace Stripes.Address
open Density Frequency Phase Window.Settling Window.Roots Finset
open scoped Classical

variable {a k d N : ℕ}

def words (a : ℕ) : Finset ℕ :=
  if big : 2^50 ≤ a then (block big).choose else ∅

theorem words_card (big : 2^50 ≤ a) : (words a).card ≤ 2*bits a := by
  rw [words,dite_eq_left big]
  exact (block big).choose_spec.1

theorem words_keep (big : 2^50 ≤ a) (hit : Seed k a d) :
    k%2^(width (bits a)+1) ∈ words a := by
  rw [words,dite_eq_left big]
  exact (block big).choose_spec.2 _ _ (by have := seed_depth hit big;omega) hit

def blockWords (r : ℕ) := (Ico (2^r) (2^(r+1))).biUnion words

theorem block_size {r : ℕ} (big : 50 ≤ r) :
    (blockWords r).card ≤ 2^r * (2*r) := by
  have low := Nat.pow_le_pow_right (by decide : 0 < 2) big
  have cap (a) (ha : a ∈ Ico (2^r) (2^(r+1))) : (words a).card ≤ 2*r := by
    obtain ⟨l,u⟩ := mem_Ico.mp ha
    have := words_card (low.trans l)
    rwa [bits,Nat.log_eq_of_pow_le_of_lt_pow l u] at this
  have size := card_biUnion_le_card_mul _ _ _ cap
  rwa [Nat.card_Ico,pow_succ,show 2^r*2-2^r=2^r by omega] at size

/-- After restricting to one 52-bit class, a further geometric
    budget of size 2^(-(n+1)) still leaves the common saving below.
    Keep all large powers symbolic. -/
theorem budget (n : ℕ) :
    (blockWords (50+n)).card * 2^(52+11258999068000+(n+1)) <
      2^(width (50+n)+1) := by
  have base := block_size (by omega : 50 ≤ 50+n)
  have small : (blockWords (50+n)).card < 2^((50+n)+1+(50+n)) := by
    rw [pow_add,pow_succ,mul_assoc]
    exact base.trans_lt (Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (by decide)) (Nat.two_pow_pos _))
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right small (Nat.two_pow_pos _))
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold width;omega)

/-- A common cover for every depth. At a finite test N only the first
    N sets are needed. This bound prevents a moving witness from
    escaping to longer and longer words at that fixed depth. -/
theorem finite_cover (rem : k%2^52=1082027908414798)
    (more : 4 < lost (cleared k) 0 0 N) :
    ∃ n < N, k%2^(width (50+n)+1) ∈ blockWords (50+n) := by
  have late : 55 ≤ N := by
    by_contra! h
    have le := lost_mono k 0 0 h.le
    rw [four_plateau rem le_rfl (by decide)] at le
    omega
  have bad : ¬ Guarded k N := fun safe => more.ne' (four_until_seed rem late safe)
  unfold Guarded at bad
  push Not at bad
  obtain ⟨d,a,before,big,hit⟩ := bad
  have nz : a≠0 := by omega
  have r : 50 ≤ bits a := Nat.le_log_of_pow_le (by decide) big
  have short : bits a < d := Nat.log_lt_of_lt_pow nz hit.1
  refine ⟨bits a-50,by omega,?_⟩
  rw [Nat.add_sub_of_le r]
  exact mem_biUnion.mpr ⟨a,mem_Ico.mpr ⟨Nat.pow_log_le_self _ nz,below a⟩,words_keep big hit⟩

theorem eventual_cover (rem : k%2^52=1082027908414798)
    (more : (places k).card+4 < k) :
    ∃ n < horizon k, k%2^(width (50+n)+1) ∈ blockWords (50+n) :=
  finite_cover rem (by have := total_loss k;omega)

end Stripes.Address
