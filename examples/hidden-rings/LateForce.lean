import OneLater

/- An actual recording detects a failure through the sparse ring
   with as many changes as the least prime factor. Arriving at the
   last mark costs a slot, and arriving later may cost one more. -/
noncomputable section
namespace LateForce
open Pattern GapWord Calendar Camera Precision Actual Hidden TwoEnds Alias
variable {w : Rates} {μ : Tree} {n k m D : ℕ}

theorem witness (comp : ¬Nat.Prime (n+2)) :
    ∃ p : Word, p.length=n+2 ∧ changes p=(n+2).minFac ∧ last p=n+2 ∧
      ∀ ν : Tree, reads (n+2) ν → 0<ν p → False := by
  let d := longest (n+2)
  let f := (n+2).minFac
  have h : n+2=f*d := (product (n+2)).symm
  have low : 2≤d := (maximum (by omega) comp).1
  have two : 2≤f := (Nat.minFac_prime (by omega : n+2≠1)).two_le
  let x := RepeatWord.word (n+2) d 1
  have marked : RingJob.marked x := RepeatWord.valid h (by omega) (by decide) low
  have c : Origin.changes x=f*1 := RepeatWord.size h low
  refine ⟨List.ofFn x,List.length_ofFn,by rw [Actual.count,c,Nat.mul_one],?_,?_⟩
  · rw [List.ofFn_succ,marked.1,last,List.length_ofFn]
  intro ν a v
  have u := (free_iff _).mp (freedom.mp a x marked v)
  have l : f≤(sym x).card := RepeatWord.copies h (by omega) 1
  omega

theorem penultimate (comp : ¬Nat.Prime (n+2)) (a : present w (n+1) D)
    (cam : agreesAfter (n+1) m μ w) (g : reads (n+2) μ) :
    m+1<(n+2).minFac := by
  obtain ⟨p,l,c,u,z⟩ := witness comp
  cases p with
  | nil => simp at l
  | cons b p =>
    cases b
    · have h := in_range p
      rw [last] at u
      rw [List.length_cons] at l
      omega
    rw [changes] at c
    rw [List.length_cons] at l
    by_contra! e
    have v := Camera.fixed cam (by omega : p.length=n+1) (by omega) [true]
    apply z μ g
    change μ (true::p)=weight w (true::p) at v
    rw [v,weight,u,List.length_cons,l]
    exact a.2.2.2

theorem after (comp : ¬Nat.Prime (n+2)) (a : present w (n+1) D)
    (le : n+2≤k) (h : Shows μ w) (cam : agreesAfter k m μ w) (g : reads (n+2) μ) :
    m<(n+2).minFac ∨ w k (n+2)=0 ∧ m=(n+2).minFac := by
  obtain ⟨p,l,c,u,z⟩ := witness comp
  have v : 0<weight w p := by rw [weight,l,u];exact a.2.2.2
  have bound : ∀ t : Word, (t++p).length=k → 0<weight w (t++p) →
      m<changes t+(n+2).minFac := by
    intro t len live
    by_contra! e
    have g0 : changes (t++p)≤m := by rw [Loss.common_count,c];exact e
    have eq : μ (t++p)=weight w (t++p) := Camera.fixed cam len g0 []
    exact z μ g (OneLater.paid_before h t (by rwa [eq]))
  obtain ⟨t,b,r,q⟩ := OneLater.one a.1 v (by omega : p.length≤k)
  have m0 := bound t b q
  by_cases hold : w k (n+2)=0
  · rcases lt_or_ge m (n+2).minFac with g0|g0
    · exact Or.inl g0
    exact Or.inr ⟨hold,by omega⟩
  have hv : 0<w k (last p) := by rw [u]; exact lt_of_le_of_ne (a.1.nonneg _ _ le) (Ne.symm hold)
  obtain ⟨t₀,b₀,r₀,q₀⟩ := OneLater.none_needed (by omega : p.length≤k) hv
  have x := bound t₀ b₀ q₀
  exact Or.inl (by omega)

end LateForce
