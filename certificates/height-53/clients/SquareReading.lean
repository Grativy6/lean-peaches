import clients.TwoReadings
import clients.OneSide

/-! An integer return of the signed row. This is the two-dimensional
identity of Huxley and Watt, arXiv:1807.05890, (1.5)-(1.7), specialized
to unweighted integers. We allow any positive or zero address strictly
below the first product outside the two prefixes. -/
namespace CleanPeaches.SquareReading
open ArithmeticFunction Finset MeanTest MovingPair

def form (H L n : ℕ) : ℤ :=
  ∑ i ∈ Ioc 0 H, ∑ j ∈ Ioc 0 L, moebius i * moebius j * ((n/(i*j):ℕ):ℤ)

def square (H n : ℕ) : ℤ := form H H n

theorem transpose (H L n : ℕ) : form H L n = form L H n := by
  rw [form,form,sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [mul_comm j i,mul_comm (moebius j)]

theorem fit {n N : ℕ} (p : 0 < n) (le : n ≤ N) :
    (∑ j ∈ Ioc 0 N, moebius j * ((n/j:ℕ):ℤ)) = 1 := by
  have h : (base N).value n = 1 := (base_value N n).trans (FirstPower.fits N n p le)
  rw [floor_reading,Nat.div_eq_of_lt (show n < N+1 by omega),
    Nat.cast_zero,mul_zero,sub_zero,show Icc 1 N = Ioc 0 N by ext; simp;omega] at h
  apply Int.cast_injective (α:=ℚ)
  simpa only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,Int.cast_one] using h

theorem row {i L n : ℕ} (ip : 0 < i) (le : n/i ≤ L) :
    (∑ j ∈ Ioc 0 L, moebius i * moebius j * ((n/(i*j):ℕ):ℤ)) =
      if i ≤ n then moebius i else 0 := by
  simp only [← Nat.div_div_eq_div_mul,mul_assoc,← mul_sum]
  split
  · rename_i h
    rw [fit (Nat.div_pos h ip) le,mul_one]
  · rename_i h
    simp [Nat.div_eq_of_lt (lt_of_not_ge h)]

theorem full (H : ℕ) {L n : ℕ} (cover : n ≤ L) : form H L n = walk (min H n) := by
  unfold form walk
  have eq : ((Ioc 0 H).filter (· ≤ n)) = Ioc 0 (min H n) := by ext; simp [le_min_iff,and_assoc]
  rw [← eq,sum_filter]
  exact sum_congr rfl fun i hi ↦ row (mem_Ioc.mp hi).1 ((Nat.div_le_self _ _).trans cover)

theorem rectangle {H L n : ℕ} (short : n < (H+1)*(L+1)) :
    form H L n = walk (min H n) + walk (min L n) - walk n := by
  rcases le_total n H with le|le
  · rw [transpose,full _ le,min_eq_right le]
    ring
  have tail : (∑ i ∈ Ioc H n, ∑ j ∈ Ioc 0 L,
      moebius i * moebius j * ((n/(i*j):ℕ):ℤ)) = ∑ i ∈ Ioc H n, moebius i := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨big,small⟩ := mem_Ioc.mp hi
    have ip : 0 < i := by omega
    have cap : n/i ≤ L := by
      by_contra! bad
      exact short.not_ge (le_trans (Nat.mul_le_mul big le_rfl)
        (by rw [Nat.mul_comm];exact (Nat.le_div_iff_mul_le ip).mp bad))
    rw [row ip cap,ite_eq_left small]
  have add : form H L n + (∑ i ∈ Ioc H n, moebius i) = walk (min L n) := by
    rw [← tail,form,sum_Ioc_consecutive _ (Nat.zero_le _) le,← form,transpose,full _ le_rfl]
  have split : walk H + (∑ i ∈ Ioc H n, moebius i) = walk n :=
    sum_Ioc_consecutive _ (Nat.zero_le _) le
  rw [min_eq_left le]
  linarith only [add,split]

theorem signed {H n : ℕ} (short : n < (H+1)^2) :
    walk n = 2*walk (min H n) - square H n := by
  rw [sq] at short
  rw [square,rectangle short]
  ring

theorem passes {H n : ℕ} (short : n < (H+1)^2) (u : ℚ)
    (h : Seed.Both u (walk (min H n)) (square H n)) : Seed.Whole (u * walk n) := by
  rw [signed short]
  exact Seed.forward _ _ _ h

theorem step (H n : ℕ) :
    square (H+1) n = square H n +
      2*(∑ j ∈ Ioc 0 H, moebius (H+1)*moebius j*((n/((H+1)*j):ℕ):ℤ)) +
      moebius (H+1)^2 * ((n/(H+1)^2:ℕ):ℤ) := by
  rw [square,form,sum_Ioc_succ_top (Nat.zero_le H),← form,transpose,
    form,sum_Ioc_succ_top (Nat.zero_le H),sum_Ioc_succ_top (Nat.zero_le H)
      (fun j ↦ moebius (H+1)*moebius j*((n/((H+1)*j):ℕ):ℤ)),square,form,sq (H+1)]
  ring

theorem next_square (H : ℕ) :
    square H ((H+1)^2) = 2*walk H - walk ((H+1)^2) + moebius (H+1)^2 := by
  have h := signed (H:=H+1) (n:=(H+1)^2) (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide))
  rw [min_eq_left (Nat.le_self_pow (by decide : 2 ≠ 0) _),step,Nat.div_self (by positivity),
    Nat.cast_one] at h
  have read := row (i:=H+1) (L:=H+1) (n:=(H+1)^2) (by omega)
    (by rw [sq,Nat.mul_div_cancel_left _ (Nat.succ_pos H)])
  rw [ite_eq_left (Nat.le_self_pow (by decide : 2 ≠ 0) _),sum_Ioc_succ_top (Nat.zero_le H),
    ← sq (H+1),Nat.div_self (by positivity),Nat.cast_one] at read
  have w : walk (H+1) = walk H + moebius (H+1) := sum_Ioc_succ_top (Nat.zero_le _) _
  linarith only [w,h,read]

theorem skip {H d : ℕ} (le : H ≤ d) (zeros : ∀ j ∈ Ioc H d, moebius j = 0) :
    walk d = walk H ∧ ∀ n : ℕ, square d n = square H n := by
  induction d,le using Nat.le_induction with
  | base => exact ⟨rfl,fun _ ↦ rfl⟩
  | succ d late ih =>
    have z := zeros (d+1) (mem_Ioc.mpr ⟨by omega,le_rfl⟩)
    obtain ⟨w,s⟩ := ih (fun i hi ↦ zeros i (mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,
      (mem_Ioc.mp hi).2.trans (Nat.le_succ _)⟩))
    constructor
    · rw [walk,sum_Ioc_succ_top (Nat.zero_le d),z,add_zero]
      exact w
    intro n
    simp [step,z,s]

theorem exact_range {H d : ℕ} (le : H ≤ d) (zeros : ∀ j ∈ Ioc H d, moebius j = 0)
    (next : moebius (d+1) ≠ 0) :
    (∀ n : ℕ, H ≤ n → n < (d+1)^2 → walk n = 2*walk H - square H n) ∧
    walk ((d+1)^2) ≠ 2*walk H - square H ((d+1)^2) := by
  obtain ⟨w,s⟩ := skip le zeros
  constructor
  · intro n hn lt
    rw [signed lt,← s]
    have t := skip (le_min le hn) (fun j hj ↦ zeros j (mem_Ioc.mpr
      ⟨(mem_Ioc.mp hj).1,(mem_Ioc.mp hj).2.trans (min_le_left ..)⟩))
    rw [t.1]
  · rw [← s,next_square,w]
    linarith only [sq_pos_of_ne_zero next]

end CleanPeaches.SquareReading
