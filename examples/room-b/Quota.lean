import RoomB

/- Sharp local cap on the number of missing branches. A group of
   m parents supplies m units and each branch takes at most two.
   A binary choice tightens this cap to zero for odd m. -/
noncomputable section
namespace Quota
open GapWord Pattern Flow Hidden Earned Masks Finset Totals Packets
variable {μ : Tree} {w : Rates} {N D r f : ℕ} {b : Bool}

def limit (b : Bool) (m : ℕ) : ℕ := if b && m%2==1 then 0 else m/2

def gone (x : ℝ) : ℕ := if x=0 then 1 else 0

theorem cap (S : Finset Word) (X : Word → ℝ)
    (t : (∑ p∈S, (D:ℝ)*X p)=S.card)
    (k : ∀ p∈S, D*X p≤2)
    (odd : b=true → ∀ p∈S, X p=0 → Even S.card) :
    (∑ p∈S, gone (X p)) ≤ limit b S.card := by
  rw [limit]
  split
  next e =>
    simp only [Bool.and_eq_true,beq_iff_eq] at e
    apply le_of_eq
    refine sum_eq_zero fun p h => ?_
    have ne : X p ≠ 0 := fun z => by have := Nat.even_iff.mp (odd e.1 p h z);omega
    simp [gone,ne]
  next =>
    have base : (∑ p∈S, ((D:ℝ)*X p+2*(gone (X p):ℝ))) ≤ ∑ _p∈S, (2:ℝ) := by
      apply sum_le_sum
      intro p h
      by_cases x : X p=0
      · simp [gone,x]
      simpa [gone,x] using k p h
    rw [sum_add_distrib,t,← mul_sum,← Nat.cast_sum,sum_const,nsmul_eq_mul] at base
    have u : 2*(∑ p∈S, (gone (X p):ℕ)) ≤ S.card := by
      exact_mod_cast (show (2:ℝ)*↑(∑ p∈S, gone (X p)) ≤ S.card by linarith only [base])
    omega

theorem left (a : optimal w 0 N D) (k : keeps μ w N D) (bit : b=true → tagged μ N D)
    (pos : 0<f) (l : r≤N) :
    (∑ p∈fibre N r f, gone (hc μ p)) ≤ limit b (ways r f) := by
  rw [← number _ _ _ l]
  apply cap (D:=D)
  · rw [← mul_sum,hc_cell k.shown a.1.1 r f l,mul_sum]
    simp [Together.paid a]
  · intro p h
    obtain ⟨i,u,g⟩ := (member _ _ _ _).mp h
    have len : (false::p).length=N+1 := by simp [i]
    have live : 0<GapWord.last (false::p) := by have := count_le p;rw [GapWord.last];omega
    rw [← two a k len live]
    exact mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left (k.shown.nonneg (false::false::p))).trans_eq
        (k.shown.fork (false::p)).symm) (Nat.cast_nonneg _)
  intro yes p h dead
  obtain ⟨i,u,g⟩ := (member _ _ _ _).mp h
  have len : (false::p).length=N+1 := by simp [i]
  have live : 0<GapWord.last (false::p) := by have := count_le p;rw [GapWord.last];omega
  have ev := necessary a k (bit yes) len live true dead
  rwa [Bundle.size,GapWord.last,changes,u,g,← number _ _ _ l] at ev

theorem right (a : optimal w 0 N D) (k : keeps μ w N D) (bit : b=true → tagged μ N D)
    (f : ℕ) : (∑ p∈byCount N f, gone (ch μ p)) ≤ limit b (N.choose f) := by
  rw [← total_count]
  apply cap (D:=D)
  · rw [← mul_sum,ch_total k.shown a,mul_sum]
    simp [Together.paid a]
  · intro p h
    obtain ⟨i,_⟩ := (by_count _ _ _).mp h
    have len : (true::p).length=N+1 := by simp [i]
    rw [← two a k len (by simp [GapWord.last])]
    exact mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (k.shown.nonneg (true::true::p))).trans_eq
        (k.shown.fork (true::p)).symm) (Nat.cast_nonneg _)
  intro yes p h dead
  obtain ⟨i,g⟩ := (by_count _ _ _).mp h
  have len : (true::p).length=N+1 := by simp [i]
  have ev := necessary a k (bit yes) len (by simp [GapWord.last]) false dead
  rwa [Bundle.size,GapWord.last,changes,i,g,ways,← total_count] at ev

end Quota
