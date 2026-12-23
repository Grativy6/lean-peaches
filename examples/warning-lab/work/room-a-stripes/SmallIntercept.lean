import SecantFactors

noncomputable section
namespace Stripes.Slide
open Polynomial Finset Density

variable {b l R : ℕ} {q c : ℤ}

theorem initial_small (bound : b ≤ 2^R)
    (size : c.natAbs ≤ 2^(R+l+1)) (short : q.natAbs ≤ 2^l) :
    (initial b b q c).natAbs ≤ 2^(b*(R+l+5)) := by
  let B := R+l+2
  have each (i : ℕ) (hi : i ∈ range (b+1)) : (c-q*i).natAbs ≤ 2^B := by
    apply (Int.natAbs_sub_le _ _).trans
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    have lo := (mem_range_succ_iff.mp hi).trans bound
    have part := Nat.mul_le_mul short lo
    rw [← pow_add,add_comm l R] at part
    unfold B
    rw [pow_succ,pow_succ]
    rw [pow_succ] at size
    omega
  have term (j : ℕ) (hj : j ∈ range (b+1)) :
      (w b j*∏ i ∈ (range (b+1)).erase j, (c-q*i)).natAbs ≤ 2^(b+b)*2^(B*b) := by
    rw [Int.natAbs_mul,Int.natAbs_prod]
    apply Nat.mul_le_mul
    · rw [Stripes.w,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast,pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (mem_range_succ_iff.mp hj))
        (Nat.choose_le_two_pow _ _)
    · apply (Finset.prod_le_prod (g:=fun _ => 2^B) (fun i hi => each i (mem_of_mem_erase hi))).trans
      rw [prod_const,card_erase_of_mem hj,card_range,Nat.add_sub_cancel,← pow_mul]
  apply (Int.natAbs_sum_le _ _).trans
  apply (sum_le_sum term).trans
  rw [sum_const,smul_eq_mul,card_range]
  apply (Nat.mul_le_mul_right _ (show b+1 ≤ 2^b from Nat.lt_two_pow_self)).trans
  rw [← pow_add,← pow_add,show b+(b+b+B*b)=b*(R+l+5) by unfold B;ring]

theorem only_real {z : ℂ} (root : Phase.F b z=0) (real : z.im=0) :
    z = -1 ∧ Odd b := by
  classical
  obtain ⟨s,card,good⟩ := Phase.pairs b
  have subset : s ⊆ (Phase.overC b).roots.toFinset := fun _ m => Phase.is_root (good _ m).2
  have miss : z ∉ s := fun m => (good _ m).1 real
  have full := card_le_card (insert_subset (Phase.is_root root) subset)
  rw [card_insert_of_notMem miss,Phase.distinct_complex] at full
  rcases Nat.even_or_odd b with even|odd
  · obtain ⟨i,eq⟩ := even
    omega
  refine ⟨?_,odd⟩
  obtain ⟨i,eq⟩ := odd
  have one : (-1:ℂ) ∈ (Phase.overC b).roots.toFinset :=
    Phase.is_root (by rw [eq]; exact Phase.odd_root i)
  by_contra diff
  have other : (-1:ℂ) ∉ insert z s := by
    intro mem
    exact (good _ ((mem_insert.mp mem).resolve_left (Ne.symm diff))).1 (by simp)
  have bad := card_le_card (insert_subset one (insert_subset (Phase.is_root root) subset))
  rw [card_insert_of_notMem other,card_insert_of_notMem miss,Phase.distinct_complex] at bad
  omega

theorem initial_complex (b : ℕ) (c q : ℤ) (z : ℂ) (eq : (q:ℂ)*z=c) :
    (initial b b q c:ℂ)=(q:ℂ)^b*((-1:ℂ)^b*Phase.F b z) := by
  have h := congrArg (fun P : ℤ[X] => aeval z P)
    (Moments.disk_sum b 0 0 b)
  simp [onDisk,Moments.clears,Moments.term,Moments.poles,pole,map_prod] at h
  rw [Phase.F,h,initial,Int.cast_sum,mul_sum]
  apply sum_congr rfl
  intro j hj
  have count : ((range (b+1)).erase j).card=b := by
    rw [card_erase_of_mem hj,card_range,Nat.add_sub_cancel]
  have term (i : ℕ) : ((c-q*i:ℤ):ℂ)=(q:ℂ)*(z-i) := by
    push_cast
    rw [← eq];ring
  rw [Int.cast_mul,Int.cast_prod]
  simp_rw [term]
  rw [prod_mul_distrib,prod_const,count]
  ring

theorem forced_minus_one (odd : ¬2 ∣ q) (zero : initial b b q c=0) :
    c = -q ∧ Odd b := by
  have qne : (q:ℂ) ≠ 0 := by
    exact_mod_cast (show q≠0 by rintro rfl;simp at odd)
  have eq : (q:ℂ)*(c/q:ℂ)=c := mul_div_cancel₀ _ qne
  have high := initial_complex b c q _ eq
  rw [zero,Int.cast_zero] at high
  have root := (mul_eq_zero.mp ((mul_eq_zero.mp high.symm).resolve_left (pow_ne_zero _ qne)))
    |>.resolve_left (by simp)
  obtain ⟨value,parity⟩ := only_real root (by simp [Complex.div_im])
  rw [value,mul_neg_one] at eq
  exact ⟨by exact_mod_cast eq.symm,parity⟩

end Stripes.Slide
