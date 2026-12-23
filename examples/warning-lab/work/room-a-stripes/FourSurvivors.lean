import DeepCountStep

noncomputable section
namespace Stripes.Deep
open Stripes.Continue Density Frequency Moments Reflection Finset

variable {a n p d m N k l x y z q i j u v e t g w : ℕ}

/-- At and after the second split each growing class replaces
    itself by one growing class and one stopping class. -/
theorem sustained (b : Live x a n p d m y) (late : 2 ≤ m)
    (r : Reach d p (m+(t+1)) N) (grow : ¬stops x a d p N m y) (g w : ℕ) :
    6*total x a d m y (t+1) g w+8*g=5*(4^(t+1)*g)+12*w := by
  induction t generalizing x m y with
  | zero =>
    obtain ⟨l,z,_,_,_,_,_,bill⟩ := grow_count b r grow
    rw [bill,empty_count,empty_count]
    ring
  | succ t ih =>
    have now := r.earlier (by omega : m+1 ≤ m+(t+1+1))
    obtain ⟨l,z,left,right,_,_,same,bill⟩ := grow_count b now grow
    have next : Reach d p (m+1+(t+1)) N := r.earlier (by omega)
    have step := next.earlier (by omega : m+1+1 ≤ m+1+(t+1))
    have diff := mt same.mp (by omega : m≠1)
    rw [bill,pow_succ _ (t+1)]
    by_cases stop : stops l a d p N (m+1) y
    · have more := ih right (by omega) next (fun h => diff (iff_of_true stop h))
      rw [halt_count left step stop]
      rw [pow_succ] at more ⊢
      linarith only [more]
    have fin : stops z a d p N (m+1) (y+2^m) := by
      by_contra miss
      exact diff (iff_of_false stop miss)
    have more := ih left (by omega) next stop
    rw [halt_count right step fin]
    rw [pow_succ] at more ⊢
    linarith only [more]

theorem one_round (tr : Transfer x a n p d) (r : Reach d p 2 N)
    (stop : stops x a d p N 1 1) (t g w : ℕ) :
    total x a d 1 1 (t+1) g w=2*(4^t*g) :=
  halt_count (initial tr x rfl) r stop t g w

theorem two_rounds (tr : Transfer x a n p d) (r : Reach d p 3 N)
    (first : ¬stops x a d p N 1 1) (stop : stops x a d p N 2 1) (t g w : ℕ) :
    total x a d 1 1 (t+2) g w=3*(4^(t+1)*g) := by
  obtain ⟨l,z,left,right,low,_,together,bill⟩ := grow_count (initial tr x rfl)
    (r.earlier (by decide : 2 ≤ 3)) first
  have ls := (move_second tr r.short (l:=l) low.symm).mpr stop
  have rs := (together.mpr rfl).mp ls
  rw [bill,halt_count left r ls,halt_count right r rs,pow_succ]
  ring

/-- At every allowed horizon of length at least two, the continuing
    parity has exactly four unresolved extensions, out of 4^(t+2). -/
theorem long_run (tr : Transfer x a n p d) (r : Reach d p (1+(t+2)) N)
    (first : ¬stops x a d p N 1 1) (second : ¬stops x a d p N 2 1) (g w : ℕ) :
    12*total x a d 1 1 (t+2) g w+32*g=11*(4^(t+2)*g)+48*w := by
  obtain ⟨l,z,left,right,low,_,together,bill⟩ := grow_count (initial tr x rfl)
    (r.earlier (by omega : 2 ≤ 1+(t+2))) first
  have ls := mt (move_second tr r.short (l:=l) low.symm).mp second
  have rs := mt (together.mpr rfl).mpr ls
  have reach : Reach d p (2+(t+1)) N := r.earlier (by omega)
  have u := sustained left (by decide) reach ls g w
  have v := sustained right (by decide) reach rs g w
  rw [bill,pow_succ _ (t+1)]
  linarith only [u,v]

theorem four (tr : Transfer x a n p d) (r : Reach d p (1+(t+2)) N)
    (first : ¬stops x a d p N 1 1) (second : ¬stops x a d p N 2 1) :
    count x a d 1 1 (t+2) .pending=4 ∧
    12*count x a d 1 1 (t+2) .lost+32=11*4^(t+2) := by
  have u := long_run tr r first second 0 1
  have v := long_run tr r first second 1 0
  rw [waiting] at u
  rw [losses] at v
  omega

end Stripes.Deep
