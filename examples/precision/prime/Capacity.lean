import Patterns

/-! Exact size of a record needed to answer the selected future coefficient
questions with an initial segment of the coefficients already supplied. -/
noncomputable section
namespace Quiet24
open New Real Finset
variable {q : ℕ} [NeZero q] {N : ℕ} {S : Finset ℕ}

/-- The reader may know the old weights, q, S and N. The identity of
the auxiliary prime is deliberately absent from its input. -/
def Fits (P : Parameters) (N : ℕ) (R : Parameters) : Prop :=
  R.q₀ = P.q₀ ∧ P.d ≤ R.d ∧
  ∀ n < N, lambdaKResidueClass R.d P.q₀ n = lambdaKResidueClass P.d P.q₀ n

def Answers (P : Parameters) (N : ℕ) (S : Finset ℕ) (A : Type) : Prop :=
  ∃ (save : Parameters → A) (read : A → S → ℝ),
    ∀ R, Fits P N R → ∀ i : S, read (save R) i = lambdaKResidueClass R.d P.q₀ i

theorem distinguish {p : ℕ} (hp : p.Prime) : Function.Injective (amount p) := by
  have pos := log_pos (show (1:ℝ) < p by exact_mod_cast hp.one_lt)
  have ne : 2 * log p ≠ 0 := (by positivity : 0 < 2 * log p).ne'
  rintro (_|_) (_|_) h <;> simp_all [amount,ne.symm]

theorem lower (P : Parameters)
    (ok : ∀ p ∈ S, N ≤ p ∧ p < P.d ∧ p.Prime ∧ p ≡ 1 [MOD P.q₀])
    {A : Type} [Fintype A] (works : Answers P N S A) :
    2^#S ≤ Fintype.card A := by
  classical
  obtain ⟨save,read,decode⟩ := works
  have all (b : S → Bool) : ∃ R, Fits P N R ∧ ∀ i : S,
      lambdaKResidueClass R.d P.q₀ i = amount i (b i) := by
    obtain ⟨R,h,f,g,gives⟩ := prescribe P rfl N
      (fun n ↦ if mem : n ∈ S then b ⟨n,mem⟩ else false) S ok
    exact ⟨R,⟨h,f,g⟩,fun i ↦ by simpa only [dite_eq_left i.property] using gives i i.property⟩
  choose R fits event using all
  have inj : Function.Injective (fun b ↦ save (R b)) := by
    intro a b ab
    funext i
    apply distinguish (ok i i.property).2.2.1
    have same := congrArg (fun z ↦ read z i) ab
    exact (event a i).symm.trans ((decode _ (fits a) i).symm.trans
      (same.trans ((decode _ (fits b) i).trans (event b i))))
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] using
    Fintype.card_le_of_injective _ inj

theorem upper (P : Parameters)
    (ok : ∀ p ∈ S, N ≤ p ∧ p < P.d ∧ p.Prime ∧ p ≡ 1 [MOD P.q₀]) :
    Answers P N S (S → Bool) := by
  refine ⟨fun R i ↦ decide (chiK R.d (i:ℕ) = -1),fun v i ↦ amount i (v i),?_⟩
  intro R h i
  obtain ⟨_,small,hp,c⟩ := ok i i.property
  have less := small.trans_le h.2.1
  have nz : ((i:ℕ) : ZMod R.d) ≠ 0 := fun z ↦ less.not_ge
    (Nat.le_of_dvd hp.pos ((ZMod.natCast_eq_zero_iff ..).mp z))
  have sign : chiK R.d (i:ℕ) = 1 ∨ chiK R.d (i:ℕ) = -1 := by
    rw [chiK_eq_legendreSym]
    exact legendreSym.eq_one_or_neg_one _ (by rwa [Int.cast_natCast])
  have cls : ((i:ℕ) : ZMod P.q₀) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff (i:ℕ) 1 P.q₀).mpr c
  rcases sign with s|s <;>
    simp [s,amount,lambdaKResidueClass,ArithmeticFunction.vonMangoldt.residueClass,cls,
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  ring

theorem exact_capacity (P : Parameters)
    (ok : ∀ p ∈ S, N ≤ p ∧ p < P.d ∧ p.Prime ∧ p ≡ 1 [MOD P.q₀]) :
    IsLeast {n : ℕ | ∃ (A : Type) (_ : Fintype A),
      Fintype.card A = n ∧ Answers P N S A} (2^#S) := by
  refine ⟨⟨S → Bool,inferInstance,by simp,upper P ok⟩,?_⟩
  rintro _ ⟨A,inst,rfl,h⟩
  exact lower P ok h

/-- A common prefix exists at every depth, for any requested number of bits. -/
theorem any_depth (hq : 18480 ∣ q) (N k : ℕ) :
    ∃ (P : Parameters) (S : Finset ℕ), P.q₀ = q ∧ N < P.d ∧ #S = k ∧
      (∀ p ∈ S, N ≤ p ∧ p < P.d ∧ p.Prime ∧ p ≡ 1 [MOD q]) ∧
      IsLeast {n : ℕ | ∃ (A : Type) (_ : Fintype A),
        Fintype.card A = n ∧ Answers P N S A} (2^k) := by
  obtain ⟨S,size,hit⟩ := abundant q N k
  obtain ⟨P,e,high,_⟩ := prime hq (W:=1) (by norm_num) (max N (S.sup id))
  have ok (p : ℕ) (hp : p ∈ S) : N ≤ p ∧ p < P.d ∧ p.Prime ∧ p ≡ 1 [MOD q] :=
    ⟨(hit p hp).1,((le_sup (f:=id) hp).trans (le_max_right ..)).trans_lt high,(hit p hp).2⟩
  refine ⟨P,S,e,(le_max_left ..).trans_lt high,size,ok,?_⟩
  rw [← size]
  apply exact_capacity
  rwa [e]

end Quiet24
end
