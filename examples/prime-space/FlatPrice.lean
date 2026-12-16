import Signature

/-! If the minimum cardinality stays flat for one step, the later
minimum is unique over *all* finite sets of natural labels. -/
namespace PrimeWorkshop.Frontier

variable {p q n k : ℕ} {A B : Roster}

def stable (n k : ℕ) (B : Roster) := best n k B ∧ serves n (k+1) B

/-- Each label on a minimum list has its own indispensable question. -/
theorem alone (opt : best n k B) (mem : p ∈ B) :
    ∃ I, valid n k I ∧ value n I ≠ 1 ∧ p ∣ value n I ∧
      ∀ q ∈ B, q.Prime → q ∣ value n I → q = p := by
  have no : ¬serves n k (B.erase p) := fun h =>
    (Finset.card_erase_lt_of_mem mem).not_ge (opt.2 _ h)
  unfold serves at no
  push Not at no
  obtain ⟨I,hi,bad,miss⟩ := no
  have uniq : ∀ q ∈ B, Nat.Prime q → q ∣ value n I → q = p := by
    intro q hq prime d
    by_contra ne
    exact miss q (Finset.mem_erase.mpr ⟨ne,hq⟩) prime d
  obtain ⟨q,hq,prime,d⟩ := opt.1 I hi bad
  exact ⟨I,hi,bad,(uniq q hq prime d) ▸ d,uniq⟩

/-- Append just one more column. Any prime surviving the indispensable
question must have its entire column support included in p's. -/
theorem pins (plan : stable n k B) (mem : p ∈ B) :
    ∃ I, valid n k I ∧ value n I ≠ 1 ∧ p ∣ value n I ∧
      ∀ q : ℕ, q.Prime → q ∣ value n I → wider n q p := by
  obtain ⟨I,ok,bad,d,only⟩ := alone plan.1 mem
  refine ⟨I,ok,bad,d,?_⟩
  intro q prime hit
  refine ⟨essential plan.1 mem,?_⟩
  intro j hj qj
  have legal : valid n (k+1) (j::I) :=
    ⟨by simpa using ok.1,List.forall_mem_cons.mpr ⟨hj,ok.2⟩⟩
  have stays : q ∣ value n (j::I) :=
    (common ..).mpr (List.forall_mem_cons.mpr ⟨qj,(common ..).mp hit⟩)
  have ne : value n (j::I) ≠ 1 := fun eq => prime.not_dvd_one (eq ▸ stays)
  obtain ⟨r,hr,pr,div⟩ := plan.2 _ legal ne
  obtain ⟨rj,ri⟩ := List.forall_mem_cons.mp ((common ..).mp div)
  exact (only r hr pr ((common ..).mpr ri)) ▸ rj

theorem top_label (plan : stable n k B) (mem : p ∈ B) (sup : wider n p q) :
    wider n q p := by
  obtain ⟨I,ok,_,d,pin⟩ := pins plan mem
  exact pin q sup.1 ((common ..).mpr fun i hi => sup.2 _ (ok.2 _ hi) ((common ..).mp d _ hi))

theorem seen_label (lo : 2 ≤ n) (plan : stable n k B) (mem : p ∈ B) : visible n p := by
  obtain ⟨I,ok,_,d,only⟩ := alone plan.1 mem
  cases I with
  | cons i rest =>
    exact ⟨i,ok.2 i (by simp),(common ..).mp d i (by simp)⟩
  | nil =>
    have hi : inside n 1 := ⟨by decide,lo⟩
    obtain ⟨q,hq,pr,dv⟩ := plan.2 [1] (by simp [valid,hi]) (by simpa [value] using
      (show n ≠ 1 by omega))
    have e := only _ hq pr (by simp [value])
    subst q
    exact ⟨1,hi,(common ..).mp dv _ (by simp)⟩

theorem stable_subset (lo : 2 ≤ n) (a : stable n k A) (b : stable n k B) : A ⊆ B := by
  intro p mem
  obtain ⟨I,ok,bad,_,pin⟩ := pins a mem
  obtain ⟨q,hq,pr,d⟩ := b.1.1 _ ok bad
  have qp := pin q pr d
  have eq := read_prime (seen_label lo b hq) qp (top_label b hq qp)
  exact eq ▸ hq

theorem stable_unique (lo : 2 ≤ n) (a : stable n k A) (b : stable n k B) : A = B :=
  Finset.Subset.antisymm (stable_subset lo a b) (stable_subset lo b a)

theorem later_stable (early : best n k A) (late : best n (k+1) B)
    (same : A.card = B.card) : stable n k B :=
  ⟨⟨fun I ok => late.1 I ⟨ok.1.trans (Nat.le_succ k),ok.2⟩,
    fun _ serve => same.ge.trans (early.2 _ serve)⟩,late.1⟩

/-- Equal prices alone determine the number of later minima. -/
theorem flat_price (lo : 2 ≤ n) (early : best n k A) (late : best n (k+1) B)
    (same : A.card = B.card) : ∃! D, best n (k+1) D := by
  refine ⟨B,late,?_⟩
  intro D h
  have eq := le_antisymm (late.2 D h.1) (h.2 B late.1)
  exact stable_unique lo (later_stable early h (same.trans eq)) (later_stable early late same)

#print axioms flat_price

end PrimeWorkshop.Frontier
