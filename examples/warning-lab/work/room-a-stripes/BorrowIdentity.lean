import StoppingWidth
import HighOnes

noncomputable section
namespace Stripes.BorrowTime
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling Lifted Reflection

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

variable {E : ℕ}

theorem borrow_iff (le : A ≤ x) (j : ℕ) :
    2^j ≤ A%2^j+(x-A)%2^j ↔ x%2^j < A%2^j := by
  have left := Nat.mod_lt A (Nat.two_pow_pos j)
  have right := Nat.mod_lt (x-A) (Nat.two_pow_pos j)
  have eq : x%2^j=(A%2^j+(x-A)%2^j)%2^j := by
    rw [← Nat.add_mod,Nat.add_sub_of_le le]
  rw [eq]
  by_cases h : A%2^j+(x-A)%2^j < 2^j
  · rw [Nat.mod_eq_of_lt h];omega
  have cross : 2^j ≤ A%2^j+(x-A)%2^j := by omega
  have bound : A%2^j+(x-A)%2^j-2^j < 2^j := by omega
  rw [Nat.mod_eq_sub_mod cross,Nat.mod_eq_of_lt bound]
  omega

theorem counted (top : A ≤ x%2^e) :
    (x.choose A).factorization 2=((Ico 1 e).filter (fun j => x%2^j < A%2^j)).card := by
  rw [borrow_cut top]
  congr 1
  ext j
  simp only [mem_filter,borrow_iff (top.trans (Nat.mod_le _ _))]

theorem under (stop : Stops A x E) (lo : 19 ≤ n) (fit : A < 2^n) (delay : n < E) :
    x%2^(E-1)=x%2^n := by
  have small := stop.first (E-1) (by omega) (by omega)
  have same := Nat.mod_mod_of_dvd x (pow_dvd_pow 2 (show n ≤ E-1 by omega))
  rwa [Nat.mod_eq_of_lt (small.trans fit)] at same

theorem ends_two (p : Prefix A a n) : A%4=2 := by
  obtain ⟨z,_,eq⟩ := p.form
  have := p.base
  omega

theorem predecessor (base : A%4=2) (old : 2 ≤ j) :
    (A-1)%2^j+1=A%2^j := by
  have dv : 4 ∣ 2^j := pow_dvd_pow 2 old
  have non : A%2^j≠0 := by
    intro z
    rw [← Nat.mod_mod_of_dvd A dv,z] at base
    contradiction
  have large : 1 < 2^j := by
    have := Nat.pow_le_pow_right (by decide : 0<2) old
    omega
  have eq := Nat.add_mod (A-1) 1 (2^j)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ A),Nat.mod_eq_of_lt large] at eq
  have h := Nat.mod_lt (A-1) (Nat.two_pow_pos j)
  rcases lt_or_eq_of_le (by omega : (A-1)%2^j+1 ≤ 2^j) with lt|full
  · rwa [Nat.mod_eq_of_lt lt,eq_comm] at eq
  rw [full,Nat.mod_self] at eq
  contradiction

/-- A borrow into a digit of the input excludes the corresponding
    borrow in the ordinary denominator. Above the units digit exactly
    one of the two occurs. -/
theorem complementary (p : Prefix A a n) (stop : Stops A x E) (delay : n < E) :
    (x.choose A).factorization 2 + ((A-1).choose (x%2^n)).factorization 2 = E-2 := by
  have lo := p.old
  have fit := p.limits.2.2.2.1
  have below := stop.first n (by omega) delay
  have high := fit.trans_le (Nat.pow_le_pow_right (by decide) delay.le)
  have cap : x%2^n ≤ (A-1)%2^E := by
    rw [Nat.mod_eq_of_lt (by omega : A-1 < 2^E)];omega
  rw [counted stop.hit,counted cap]
  let S := Ico 2 E
  let f := fun j => x%2^j < A%2^j
  have digit := ends_two p
  have first : ((Ico 1 E).filter f) = S.filter f := by
    ext j
    simp only [S,f,mem_filter,mem_Ico]
    by_cases initial : j=1
    · subst j;omega
    omega
  have second : ((Ico 1 E).filter (fun j => (A-1)%2^j < x%2^n%2^j)) =
      S.filter (fun j => ¬f j) := by
    ext j
    simp only [S,f,mem_filter,mem_Ico]
    by_cases initial : j=1
    · subst j;omega
    by_cases room : 2 ≤ j ∧ j < E
    · have prev := predecessor digit room.1
      have equal : x%2^n%2^j=x%2^j := by
        rw [← under stop (by omega) fit delay,Nat.mod_mod_of_dvd _
          (pow_dvd_pow 2 (by omega : j ≤ E-1))]
      omega
    omega
  rw [first,second,card_filter_add_card_filter_not]
  exact Nat.card_Ico _ _

end Stripes.BorrowTime
