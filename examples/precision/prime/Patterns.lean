import Next24

/-! The common prefix is a prefix of the arithmetic weights with d
omitted. A single new legal d realizes all prescribed bits at once. -/
namespace Quiet24
open New Finset Real
noncomputable section
variable {q : ℕ} [NeZero q]

theorem prescribe (P : Parameters) (hq : P.q₀ = q) (N : ℕ)
    (b : ℕ → Bool) (S : Finset ℕ)
    (ok : ∀ p ∈ S, N ≤ p ∧ p < P.d ∧ p.Prime ∧ p ≡ 1 [MOD q]) :
    ∃ R : Parameters, R.q₀ = q ∧ P.d ≤ R.d ∧
      (∀ n < N, lambdaKResidueClass R.d q n = lambdaKResidueClass P.d q n) ∧
      ∀ p ∈ S, lambdaKResidueClass R.d q p = amount p (b p) := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨P,hq,le_rfl,fun _ _ ↦ rfl,by simp⟩
  | insert p S top ih =>
    obtain ⟨lo,hi,hp,c⟩ := ok p (mem_insert_self ..)
    obtain ⟨D,h,e,prev,held⟩ := ih (fun l hl ↦ ok l (mem_insert_of_mem hl))
    obtain ⟨R,g,f,still,hit⟩ := next D h hp c (hi.trans_le e) (b p) D.d
    refine ⟨R,g,e.trans f.le,fun n hn ↦ (still n (hn.trans_le lo)).trans (prev n hn),?_⟩
    intro l hl
    rcases mem_insert.mp hl with rfl | old
    · exact hit
    exact (still l (top l old)).trans (held l old)

/-- For any finite request there is one common prefix, chosen before
the pattern. The auxiliary primes can all be taken beyond X. -/
theorem patterns (hq : 18480 ∣ q) (N X : ℕ) (S : Finset ℕ)
    (ok : ∀ p ∈ S, N ≤ p ∧ p.Prime ∧ p ≡ 1 [MOD q]) :
    ∃ P : Parameters, P.q₀ = q ∧ X < P.d ∧ ∀ b : ℕ → Bool,
      ∃ R : Parameters, R.q₀ = q ∧ X < R.d ∧
        (∀ n < N, lambdaKResidueClass R.d q n = lambdaKResidueClass P.d q n) ∧
        ∀ p ∈ S, lambdaKResidueClass R.d q p = amount p (b p) := by
  obtain ⟨P,h,far,_⟩ := prime hq (W:=1) (by norm_num) (max X (S.sup id))
  have high := (le_max_left ..).trans_lt far
  refine ⟨P,h,high,?_⟩
  intro b
  have legal (p : ℕ) (hp : p ∈ S) : N ≤ p ∧ p < P.d ∧ p.Prime ∧ p ≡ 1 [MOD q] :=
    ⟨(ok p hp).1,((le_sup (f:=id) hp).trans (le_max_right ..)).trans_lt far,(ok p hp).2⟩
  obtain ⟨R,s,g,kept,changed⟩ := prescribe P h N b S legal
  exact ⟨R,s,high.trans_le g,kept,changed⟩

theorem abundant (q : ℕ) [NeZero q] (N k : ℕ) :
    ∃ S : Finset ℕ, #S = k ∧ ∀ p ∈ S, N ≤ p ∧ p.Prime ∧ p ≡ 1 [MOD q] := by
  induction k with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨S,size,h⟩ := ih
    obtain ⟨p,far,hp,c⟩ := Nat.forall_exists_prime_gt_and_modEq (max N (S.sup id))
      (NeZero.ne q) (Nat.coprime_one_left q)
    have high := (le_max_right ..).trans_lt far
    have fresh : p ∉ S := fun mem ↦ high.not_ge (le_sup (f:=id) mem)
    refine ⟨insert p S,by rw [card_insert_of_notMem fresh,size],?_⟩
    intro l hl
    rcases mem_insert.mp hl with rfl | old
    · exact ⟨(le_max_left ..).trans far.le,hp,c⟩
    exact h l old

end
end Quiet24
