import AfterHalf

noncomputable section
namespace Stripes.Deep
open Stripes.Continue Center Density Frequency Moments Polynomial

variable {x a n p d m N k y h q i j : ℕ}

/-- m counts shifts after the original split. One short segment
    suffices for every descendant through this value of m. -/
structure Reach (d p m N : ℕ) : Prop where
  cover : tri (d+1) ≤ N
  short : N < 2^d
  budget : baseOrder d p+3*m ≤ N

theorem Reach.earlier (r : Reach d p m N) (le : i ≤ m) : Reach d p i N :=
  ⟨r.cover,r.short,by have := r.budget;omega⟩

theorem reach_of_lt (t : Transfer k a n p d)
    (low : baseOrder d p+3*m < 2^d) : Reach d p m (2^d-1) := by
  have cap := (tri_mono (Nat.le_succ (d+1))).trans_lt
    (two_more (by have := t.terms.1;omega : 5 ≤ d))
  exact ⟨by omega,by omega,by omega⟩

def addr (a d y : ℕ) := a+2^d*y
def indexAt (k a d m y : ℕ) := symbol k (addr a d y) (d+m)
def poly (k a d N : ℕ) := onDisk a d (segment k (min k N))

theorem address (lo : a < 2^d) (lt : y < 2^m) : addr a d y < 2^(d+m) := by
  have h := Nat.mul_le_mul_left (2^d) lt
  rw [pow_add]
  change _*(y+1) ≤ _ at h
  rw [Nat.mul_succ] at h
  unfold addr
  omega

theorem plus (a d m y : ℕ) :
    addr a d (y+2^m)=addr a d y+2^(d+m) := by
  rw [addr,addr,pow_add,mul_add,add_assoc]

theorem away (odd : Odd y) (short : N < 2^d) : N < addr a d y := by
  have := Nat.le_mul_of_pos_right (2^d) (show 0<y by obtain ⟨i,hi⟩:=odd;omega)
  unfold addr
  omega

/-- A translated polynomial keeping both degrees gains exactly
    two powers per shift, even when we examine all shifts at once. -/
theorem carried {P : ℤ[X]} (start : Layer P h 2) (lt : y < 2^m)
    (top : degree2 (onDisk y m P)=2) : Layer (onDisk y m P) (h+2*m) 2 := by
  obtain ⟨v,j,sub,upper,_⟩ := Frequency.content_bound start m lt
  rw [sub.degree] at top
  subst j
  have lower : (2:ℤ)^(h+2*m) ∣ (onDisk y m P).coeff 2 := by
    obtain ⟨Q,eq,_⟩ := start
    rw [eq,disk_mul,show onDisk y m (C ((2:ℤ)^h))=C ((2:ℤ)^h) by simp [onDisk],
      coeff_C_mul,onDisk_coeff,pow_add,show 2*m=m*2 by omega,pow_mul]
    exact mul_dvd_mul dvd_rfl (dvd_mul_left _ _)
  have enough : h+2*m ≤ v := by
    by_contra! bad
    have := coeff_top sub
    exact this (by
      rw [atQ,show (v:ℤ)+1=((v+1:ℕ):ℤ) by simp,high_int]
      exact dvd_trans (pow_dvd_pow _ bad) lower)
  rwa [show h+2*m=v by omega]

/-- The short segment accounts for EVERY sample eventually appended.
    The linear bound replaces a triangular cutoff at depth d+m. -/
theorem short_index (t : Transfer k a n p d) (r : Reach d p m N)
    (odd : Odd y) (lt : y < 2^m) :
    degree2 (onDisk y m (poly k a d N))+1=indexAt k a d m y := by
  have lo := address t.seed.1 lt
  have far : N < addr a d y := away odd r.short
  have empty : samples (min k N) (addr a d y) (d+m)=0 := by
    rw [samples,ite_eq_right (by omega)]
  have full := symbol_eq (k:=k) lo
  unfold poly indexAt
  rw [Lift.compose_disk,← addr]
  by_cases small : k ≤ N
  · rw [min_eq_left small] at empty ⊢
    rw [size_eq] at full
    omega
  obtain ⟨le,s,unit,parent⟩ := t.parent r.cover r.short
  obtain ⟨v,j,part,cap,_⟩ := Frequency.content_bound parent m lt
  rw [Lift.compose_disk,← addr] at part
  have valid : Ready k (addr a d y) (d+m) (min k N) := by
    have base : C ((2:ℤ)^(d+s)) ∣ onDisk a d (Stripes.base (min k N)) := by
      rw [rest_eq le]
      obtain ⟨Q,hQ⟩ := unit.divides
      rw [hQ,pow_add,C_mul]
      exact ⟨X*Q,by ring⟩
    have div := Lift.under_dvd base y m
    rw [Lift.compose_disk,← addr] at div
    refine ⟨v,d+s,by rw [part.degree];exact part,div,?_⟩
    have := r.budget
    omega
  have := same_symbol lo valid (min_le_left _ _)
  omega

end Stripes.Deep
