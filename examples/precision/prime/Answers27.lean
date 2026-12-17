import Threshold27

/-! Same cutoff and same box of twists, the identity of d withheld.
The state space is the class admitted by the analytic selector. -/
noncomputable section
namespace Twist27
open New Real Finset Quiet24
open scoped Classical
variable {q N : ℕ} [NeZero q] {β H : ℝ} {S : Finset ℕ}

def word (q : ℕ) (S : Finset ℕ) (P : Parameters) : S → Bool :=
  fun i ↦ decide (0 < lambdaKResidueClass P.d q i)

/-- The answer words still possible at a given centered difference. -/
def answers (q : ℕ) [NeZero q] (β H : ℝ) (N : ℕ) (S : Finset ℕ) (reading : ℝ) :
    Set (S → Bool) :=
  {v | ∃ R : Parameters, R.q₀ = q ∧ Clear q β H R ∧
         gap R q 1 N = reading ∧ word q S R = v}

/-- First move beyond the requested primes. Assign the word. Finally
move into the prescribed box, keeping all decisions at once. -/
theorem extend (P : Parameters) (hq : P.q₀ = q) (above : 1/2 < β) (H : ℝ)
    (early : N ≤ P.d^2) (eligible : ∀ p ∈ S, N ≤ p ∧ p.Prime ∧ p ≡ 1 [MOD q])
    (v : S → Bool) (X : ℕ) :
    ∃ R : Parameters, R.q₀ = q ∧ X < R.d ∧ Clear q β H R ∧
      (∀ j < N, lambdaKResidueClass R.d q j = lambdaKResidueClass P.d q j) ∧
      (∀ y : ℝ, 0 < y → y ≤ N → ramp R q y = ramp P q y) ∧ word q S R = v := by
  obtain ⟨U,u,high,_,prev⟩ := clone P hq above H (max N (S.sup id))
  have ok (p : ℕ) (h : p ∈ S) : N ≤ p ∧ p < U.d ∧ p.Prime ∧ p ≡ 1 [MOD q] :=
    ⟨(eligible p h).1,((le_sup (f:=id) h).trans (le_max_right ..)).trans_lt high,(eligible p h).2⟩
  obtain ⟨V,t,hV,fixed,hit⟩ := prescribe U u N
    (fun p ↦ if h : p ∈ S then v ⟨p,h⟩ else false) S ok
  obtain ⟨R,r,big,good,keep⟩ := clone V t above H (max X P.d)
  have far : U.d ≤ V.d^2 := hV.trans (by simpa using Nat.pow_le_pow_right V.d_prime.pos (by decide : 1 ≤ 2))
  have all (j : ℕ) (h : j < N) : lambdaKResidueClass R.d q j = lambdaKResidueClass P.d q j :=
    (keep j ((h.trans ((le_max_left ..).trans_lt high)).trans_le far)).trans
      ((fixed j h).trans (prev j (h.trans_le early)))
  refine ⟨R,r,(le_max_left ..).trans_lt big,good,all,?_,?_⟩
  · have fit : Fits P N R := ⟨r.trans hq.symm,(le_max_right ..).trans big.le,
      by simpa only [hq] using all⟩
    intro y lo hi
    simpa only [past,hq] using congrFun (unchanged fit) ⟨y,lo,hi⟩
  · funext i
    have pos := log_pos (Nat.one_lt_cast.mpr (ok i i.property).2.2.1.one_lt)
    have e : lambdaKResidueClass R.d q i = amount i (v i) := by
      rw [keep i ((ok i i.property).2.1.trans_le far)]
      simpa only [dite_eq_left i.property] using hit i i.property
    unfold word
    rw [e]
    have nonzero := mul_pos (by norm_num : (0:ℝ) < 2) pos
    cases v i <;> simp [amount,nonzero]

theorem all_words (P : Parameters) (hq : P.q₀ = q) (above : 1/2 < β) (H : ℝ)
    (start : 0 < N) (early : N ≤ P.d^2)
    (eligible : ∀ p ∈ S, N ≤ p ∧ p.Prime ∧ p ≡ 1 [MOD q]) :
    answers q β H N S (gap P q 1 N) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro v
  obtain ⟨R,r,_,good,_,agree,w⟩ := extend P hq above H early eligible v 0
  refine ⟨R,r,good,?_,w⟩
  rw [gap_eq,gap_eq,agree N (Nat.cast_pos.mpr start) le_rfl,Nat.cast_one,at_one,at_one]

theorem identified (P : Parameters) (hq : P.q₀ = q) (box : Clear q β H P) (S : Finset ℕ)
    (after : P.d^2 < N) :
    answers q β H N S (gap P q 1 N) = {word q S P} := by
  ext v
  constructor
  · rintro ⟨R,r,_,e,rfl⟩
    have ord := (Nat.one_le_pow 2 _ P.d_prime.pos).trans_lt after
    have eq := two_samples P hq R (by decide : 0 < 1) ord after e.symm
    have same : R = P := by
      have m := r.trans hq.symm
      cases R
      cases P
      congr
    rw [same]; exact Set.mem_singleton _
  · rintro rfl
    exact ⟨P,hq,box,rfl,rfl⟩

theorem count (P : Parameters) (hq : P.q₀ = q) (above : 1/2 < β) (box : Clear q β H P)
    (start : 0 < N) (eligible : ∀ p ∈ S, N ≤ p ∧ p.Prime ∧ p ≡ 1 [MOD q]) :
    (answers q β H N S (gap P q 1 N)).ncard = if N ≤ P.d^2 then 2^#S else 1 := by
  split
  · rename_i h
    rw [all_words P hq above H start h eligible,Set.ncard_univ,Nat.card_eq_fintype_card]
    simp
  · rename_i h
    rw [identified P hq box S (lt_of_not_ge h),Set.ncard_singleton]

/-- Same actual prime, same box and same future questions at both cutoffs. -/
theorem transition (P : Parameters) (hq : P.q₀ = q) (above : 1/2 < β)
    (box : Clear q β H P) (k : ℕ) :
    ∃ S : Finset ℕ, #S = k ∧
      (∀ p ∈ S, P.d^2+1 ≤ p ∧ p.Prime ∧ p ≡ 1 [MOD q]) ∧
      (answers q β H (P.d^2) S (gap P q 1 (P.d^2))).ncard = 2^k ∧
      (answers q β H (P.d^2+1) S (gap P q 1 (P.d^2+1))).ncard = 1 := by
  obtain ⟨S,h,g⟩ := abundant q (P.d^2+1) k
  have pos : 0 < P.d^2 := pow_pos P.d_prime.pos _
  have f (p : ℕ) (hp : p ∈ S) := And.intro (Nat.le_of_succ_le (g p hp).1) (g p hp).2
  refine ⟨S,h,g,?_,?_⟩
  · rw [count P hq above box pos f,ite_eq_left le_rfl,h]
  · rw [identified P hq box S (Nat.lt_succ_self _),Set.ncard_singleton]

end Twist27
end
