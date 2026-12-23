import ExitWitness
noncomputable section
namespace Window.High
open Finset Window.Block Window.K Window.Warning

variable {k n a b c : ℕ}

theorem strip (big : 5≤k) (d : n+1∣Nat.lcmUpto k) (miss : ¬n+1∣Nat.lcmUpto k/2) :
    fullDepth k n := by
  have l : 2^k.log2∣Nat.lcmUpto k := Finset.dvd_lcm (s:=Icc 1 k)
    (f:=id) (b:=2^k.log2) (mem_Icc.mpr ⟨Nat.two_pow_pos _,Nat.log2_self_le (by omega)⟩)
  have u : ¬2^(k.log2+1)∣Nat.lcmUpto k := by
    intro high
    rw [Nat.prime_two.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero _),
      Nat.factorization_lcmUpto _ Nat.prime_two] at high
    have v := (Nat.le_log_iff_pow_le (by decide : 1<2) (by omega : k≠0)).mp high
    exact (Nat.not_succ_le_self _ ((Nat.le_log2 (by omega : k≠0)).mpr v))
  refine ⟨?_,fun h => u (dvd_trans h d)⟩
  obtain ⟨x,e⟩ := d
  have ox : Odd x := by
    rw [←Nat.not_even_iff_odd]
    rintro ⟨i,rfl⟩
    apply miss
    rw [e,mul_add,←mul_two,Nat.mul_div_cancel _ (by decide : 0<2)]
    exact dvd_mul_right _ _
  rw [e] at l
  exact ((Nat.coprime_two_left.mpr ox).pow_left _).dvd_of_dvd_mul_right l

theorem inner (big : 5≤k) (odd : Odd k) (hit : Extra n k) (later : n≠2*k+1)
    (d : n+1∣Nat.lcmUpto k) (miss : ¬n+1∣Nat.lcmUpto k/2) :
    9≤k ∧ k≠11 ∧ n=selected k := by
  obtain ⟨a,b,c,_⟩ := (check_one big odd n).mp ⟨hit,later,strip big d miss⟩
  exact ⟨a,b,c⟩

def Kept (k n : ℕ) :=
  n+1∣Nat.lcmUpto k/2 ∨
  (9≤k ∧ k≠11 ∧ n=selected k ∧ n+1∣Nat.lcmUpto k) ∨ Rival k n

theorem two_routes (big : 5≤k) (odd : Odd k) (n : ℕ) :
    Extra n k ↔ n=2*k+1 ∨
      (2*k+1<n ∧ Kept k n ∧ (along n k).2=2^((along n k).2).log2) := by
  constructor
  · intro hit
    have first := (later_iff _ _ big odd).mp hit
    rcases first with h|⟨gt,h,test⟩
    · exact .inl h
    refine .inr ⟨gt,?_,test⟩
    by_cases ordinary : n+1∣Nat.lcmUpto k/2
    · exact .inl ordinary
    rcases h with d|other
    · obtain ⟨a,b,c⟩ := inner big odd hit gt.ne' d ordinary
      exact .inr (.inl ⟨a,b,c,d⟩)
    exact .inr (.inr other)
  · rintro (rfl|⟨h,_,t⟩)
    · exact halfway _
    rw [along_exact] at t
    exact (power_iff _ _).mpr ⟨by omega,_,t⟩

def OutsideHalf (k n : ℕ) :=
  Extra n k ∧ n≠2*k+1 ∧ ¬n+1∣Nat.lcmUpto k/2

theorem at_most_two (big : 5≤k) (odd : Odd k)
    (p : OutsideHalf k a) (q : OutsideHalf k b) (s : OutsideHalf k c) :
    a=b ∨ a=c ∨ b=c := by
  have pair {x y : ℕ} (A : OutsideHalf k x) (B : OutsideHalf k y)
      (m : (x+1∣Nat.lcmUpto k) ↔ (y+1∣Nat.lcmUpto k)) : x=y := by
    by_cases d : x+1∣Nat.lcmUpto k
    · exact (inner big odd A.1 A.2.1 d A.2.2).2.2.trans
        (inner big odd B.1 B.2.1 (m.mp d) B.2.2).2.2.symm
    exact unique_outside big odd A.1 B.1 A.2.1 B.2.1 d (m.not.mp d)
  by_cases h : (a+1∣Nat.lcmUpto k) ↔ (b+1∣Nat.lcmUpto k)
  · exact .inl (pair p q h)
  by_cases g : (a+1∣Nat.lcmUpto k) ↔ (c+1∣Nat.lcmUpto k)
  · exact .inr (.inl (pair p s g))
  exact .inr (.inr (pair q s (by tauto)))

theorem one_before (big : 5≤k) (odd : Odd k) (under : k<524287)
    (p : OutsideHalf k a) (q : OutsideHalf k b) : a=b := by
  have A := no_exception_below big under odd p.1 p.2.1
  have B := no_exception_below big under odd q.1 q.2.1
  exact (inner big odd p.1 p.2.1 A p.2.2).2.2.trans
    (inner big odd q.1 q.2.1 B q.2.2).2.2.symm

end Window.High
