import AllBlocks
noncomputable section
namespace Window.High
open Finset Window.Block Window.K Window.Warning

variable {u r x y n k m : ℕ}

/-- Strict ceiling from the ordinary list. No divisibility by L is assumed. -/
def Later (u r x : ℕ) := Qualifies u r x ∧
  2^u*x ≤ Nat.lcmUpto (allowance u r) ∧ row u x≠2*allowance u r+1

theorem Later.ends (lo : 3≤u) (a : Later u r x) (e : r=2^(u-2)) :
    4≤u ∧ x%4=1 := by
  subst r
  have ne : x≠3 := by
    rintro rfl
    exact a.2.2 (quarter_half _ lo)
  have hi : 4≤u := by
    by_contra! h
    rw [show u=3 by omega] at a
    exact ne (eleven_strict a.1 a.2.1)
  exact ⟨hi,(quarter_restriction hi a.1).resolve_left ne⟩

theorem Later.one (lo : 3≤u) (p : 0 < r) (cap : 2*r≤2^u) (a : Later u r x) :
    fee u r ≤ 2*u-3 ∧ Reacts u r x 1 (fee u r) := by
  refine full_response lo p cap a.1.1 (by decide) ?_
  intro e
  obtain ⟨big,tail⟩ := a.ends lo e
  exact (quarter_at_four (by omega) a.1.1 (by decide)).mpr tail

theorem later_unique (lo : 3≤u) (p : 0 < r) (cap : 2*r≤2^u)
    (a : Later u r x) (b : Later u r y) : x=y := by
  refine compare_full lo p cap a.1 b.1 ?_
  intro e
  obtain ⟨big,tail⟩ := a.ends lo e
  exact (quarter_at_four (by omega) a.1.1 b.1.1).mpr (tail.trans (b.ends lo e).2.symm)

-- The highest power of two at most k.
theorem layout (big : 9≤k) (odd : Odd k) :
    3≤k.log2 ∧ ∃ r, 0 < r ∧ 2*r≤2^k.log2 ∧ k=allowance k.log2 r := by
  have lo := Nat.log2_self_le (by omega : k≠0)
  have hi := (Nat.log2_lt (by omega : k≠0)).mp (Nat.lt_succ_self k.log2)
  rw [Nat.pow_succ] at hi
  have h : 3≤k.log2 := (Nat.le_log2 (by omega : k≠0)).mpr (by omega)
  have e : 2^k.log2 = 2*2^(k.log2-1) := by
    rw [←Nat.pow_succ',Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1≤k.log2)]
  have := Nat.odd_iff.mp odd
  exact ⟨h,(k+1-2^k.log2)/2,by omega,by omega,by unfold allowance;omega⟩

def UpperTest (k n : ℕ) :=
    HasDepth (n+1) k.log2 ∧ n+1≤Nat.lcmUpto k ∧ 2^(2*k)∣ways n k ∧ n≠2*k+1

theorem unpack (a : UpperTest k n) (e : k=allowance k.log2 r) :
    ∃ x, n=row k.log2 x ∧ Later k.log2 r x := by
  obtain ⟨v,b,c,d⟩ := a
  obtain ⟨x,ox,h⟩ := depth_form v
  have eq : n=row k.log2 x := by rw [row,←h,Nat.add_sub_cancel]
  refine ⟨x,eq,?_⟩
  rw [Later,Qualifies,←e,←h,←eq]
  exact ⟨⟨ox,by omega,c⟩,b,d⟩

theorem test_unique (big : 9≤k) (odd : Odd k) (a : UpperTest k n) (b : UpperTest k m) :
    n=m := by
  obtain ⟨lo,r,p,cap,e⟩ := layout big odd
  obtain ⟨x,f,X⟩ := unpack a e
  obtain ⟨y,g,Y⟩ := unpack b e
  rw [f,g,later_unique lo p cap X Y]

theorem high_divides (big : 5≤k) (odd : Odd k) (hit : Extra n k) (late : n≠2*k+1)
    (v : HasDepth (n+1) k.log2) : n+1∣Nat.lcmUpto k := by
  obtain ⟨x,ox,h⟩ := depth_form v
  have dl := even_divisor big odd hit late
  have d : 2^k.log2∣Nat.lcmUpto k := Finset.dvd_lcm
    (s:=Icc 1 k) (f:=id) (b:=2^k.log2)
    (mem_Icc.mpr ⟨Nat.two_pow_pos _,Nat.log2_self_le (by omega)⟩)
  obtain ⟨c,C⟩ := d
  rw [h,C,mul_assoc] at dl
  have small := (Nat.coprime_two_right.mpr ox).dvd_of_dvd_mul_right
    ((Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos _)).mp dl)
  rw [h,C];exact Nat.mul_dvd_mul_left _ small

theorem high_hit (big : 5≤k) (odd : Odd k) (hit : Extra n k) (late : n≠2*k+1)
    (v : HasDepth (n+1) k.log2) : UpperTest k n := by
  exact ⟨v,Nat.le_of_dvd (Nat.lcmUpto_pos _) (high_divides big odd hit late v),
    halfway_divides _ _ hit,late⟩

theorem high_unique (big : 5≤k) (odd : Odd k)
    (a : Extra n k) (b : Extra m k) (na : n≠2*k+1) (nb : m≠2*k+1)
    (x : HasDepth (n+1) k.log2) (y : HasDepth (m+1) k.log2) : n=m := by
  by_cases lo : 9≤k
  · exact test_unique lo odd (high_hit big odd a na x) (high_hit big odd b nb y)
  have := Nat.odd_iff.mp odd
  rcases (by omega : k=5 ∨ k=7) with rfl|rfl
  · exact (na ((five_iff n).mp a)).elim
  · exact (na ((seven_iff n).mp a)).elim

end Window.High
