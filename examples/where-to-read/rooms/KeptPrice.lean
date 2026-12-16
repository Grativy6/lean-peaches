import FlatPrice

/-! The price of keeping some old names when the optimum stays flat.
The rosters are unrestricted, including names outside any reduced pool. -/
namespace PrimeWorkshop.Frontier

variable {n k p q r : ℕ} {A D T X : Roster} {I : List ℕ}

/-- An early panel answered by exactly p among the labels in D. -/
structure PrivatePanel (n k : ℕ) (D : Roster) (p : ℕ) (I : List ℕ) : Prop where
  validAt : valid n k I
  needed : value n I ≠ 1
  hit : p ∣ value n I
  only : ∀ r ∈ D, r.Prime → r ∣ value n I → r = p

theorem PrivatePanel.cover (h : PrivatePanel n k D p I) (plan : stable n k D)
    (hp : p ∈ D) (pr : q.Prime) (d : q ∣ value n I) : wider n q p := by
  refine ⟨essential plan.1 hp, ?_⟩
  intro j hj seen
  have ok : valid n (k+1) (j::I) :=
    ⟨by simpa using h.validAt.1,List.forall_mem_cons.mpr ⟨hj,h.validAt.2⟩⟩
  have hit : q ∣ value n (j::I) :=
    (common ..).mpr (List.forall_mem_cons.mpr ⟨seen,(common ..).mp d⟩)
  have bad : value n (j::I) ≠ 1 := fun eq => pr.not_dvd_one (eq ▸ hit)
  obtain ⟨r,hr,prime,div⟩ := plan.2 _ ok bad
  obtain ⟨rj,ri⟩ := List.forall_mem_cons.mp ((common ..).mp div)
  exact (h.only r hr prime ((common ..).mpr ri)) ▸ rj

/-- Two different names on an optimum cannot both be replaced by p. -/
theorem one_replacement (early : best n k A) (hq : q ∈ A) (hr : r ∈ A)
    (qp : wider n q p) (rp : wider n r p) : r = q := by
  by_contra ne
  obtain ⟨fresh,next⟩ := exchange early hq qp
  have rem : r ∈ A.erase q := Finset.mem_erase.mpr ⟨ne,hr⟩
  have diff : p ≠ r := fun eq => fresh (eq.symm ▸ rem)
  exact (exchange next (Finset.mem_insert_of_mem rem) rp).1
    (Finset.mem_erase.mpr ⟨diff,Finset.mem_insert_self ..⟩)

/-- Even when the later roster is allowed to be much larger, it must
answer this panel with a prime outside the obsolete names of A. -/
theorem PrivatePanel.avoid (h : PrivatePanel n k D p I) (lo : 2 ≤ n)
    (early : best n k A) (plan : stable n k D) (hp : p ∈ D) (later : serves n (k+1) T) :
    ∃ r ∈ T \ (A \ D), r.Prime ∧ r ∣ value n I := by
  by_cases alt : ∃ q ∈ A \ D, q.Prime ∧ q ∣ value n I
  · obtain ⟨q,hq,pr,d⟩ := alt
    obtain ⟨hq,out⟩ := Finset.mem_sdiff.mp hq
    have qp := h.cover plan hp pr d
    have no : ¬wider n p q := fun pq =>
      out ((read_prime (seen_label lo plan hp) pq qp) ▸ hp)
    obtain ⟨j,hj,pj,miss⟩ : ∃ j, inside n j ∧ p ∣ n.choose j ∧ ¬q ∣ n.choose j := by
      by_contra! all
      exact no ⟨pr,all⟩
    have ok : valid n (k+1) (j::I) :=
      ⟨by simpa using h.validAt.1,List.forall_mem_cons.mpr ⟨hj,h.validAt.2⟩⟩
    have hit : p ∣ value n (j::I) :=
      (common ..).mpr (List.forall_mem_cons.mpr ⟨pj,(common ..).mp h.hit⟩)
    obtain ⟨r,hr,prime,div⟩ := later _ ok (fun eq => qp.1.not_dvd_one (eq ▸ hit))
    obtain ⟨rj,ri⟩ := List.forall_mem_cons.mp ((common ..).mp div)
    have rd := (common ..).mpr ri
    refine ⟨r,Finset.mem_sdiff.mpr ⟨hr,?_⟩,prime,rd⟩
    intro old
    have eq := one_replacement early hq (Finset.mem_sdiff.mp old).1 qp
      (h.cover plan hp prime rd)
    exact miss (eq ▸ rj)
  · obtain ⟨r,hr,pr,d⟩ := later I ⟨h.validAt.1.trans (Nat.le_succ k),h.validAt.2⟩ h.needed
    exact ⟨r,Finset.mem_sdiff.mpr ⟨hr,fun old => alt ⟨r,old,pr,d⟩⟩,pr,d⟩

/-- Different private panels, one for each label of D, require distinct
replies even when T uses other names. -/
theorem outside_count (lo : 2 ≤ n) (early : best n k A) (plan : stable n k D)
    (later : serves n (k+1) T) : D.card ≤ (T \ (A \ D)).card := by
  classical
  have get (p : ℕ) (hp : p ∈ D) : ∃ I, PrivatePanel n k D p I := by
    obtain ⟨I,a,b,c,d⟩ := alone plan.1 hp
    exact ⟨I,a,b,c,d⟩
  choose! panel cert using get
  choose! f mem prime hit using fun p hp => (cert p hp).avoid lo early plan hp later
  refine Finset.card_le_card_of_injOn f (fun p hp => mem p hp) ?_
  intro p hp q hq eq
  have incl := (cert p hp).cover plan hp (prime p hp) (hit p hp)
  have d : f p ∣ value n (panel q) := eq.symm ▸ hit q hq
  exact (cert q hq).only _ hp incl.1 ((common ..).mpr fun j hj =>
    incl.2 j ((cert q hq).validAt.2 j hj) ((common ..).mp d j hj))

/-- Every subset of an earlier optimum may be kept. Its union with
the later optimum is a cheapest extension at a flat price. -/
theorem kept_price (lo : 2 ≤ n) (early : best n k A) (late : best n (k+1) D)
    (flat : A.card = D.card) (old : X ⊆ A) :
    serves n (k+1) (D ∪ X) ∧
    ∀ T, X ⊆ T → serves n (k+1) T → D.card + (X \ D).card ≤ T.card := by
  constructor
  · intro I ok bad
    obtain ⟨q,mem,pr,d⟩ := late.1 I ok bad
    exact ⟨q,Finset.mem_union_left _ mem,pr,d⟩
  intro T keep good
  have le := outside_count lo early (later_stable early late flat) good
  have less : T \ (A \ D) ⊆ T \ (X \ D) := by
    intro p hp
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp hp
    exact Finset.mem_sdiff.mpr ⟨a,fun h => b (Finset.mem_sdiff.mpr
      ⟨old (Finset.mem_sdiff.mp h).1,(Finset.mem_sdiff.mp h).2⟩)⟩
  have sub : X \ D ⊆ T := fun _ h => keep (Finset.mem_sdiff.mp h).1
  exact (Nat.add_le_add_right (le.trans (Finset.card_le_card less)) _).trans_eq
    (Finset.card_sdiff_add_card_eq_card sub)

theorem cheapest_extension (lo : 2 ≤ n) (early : best n k A) (late : best n (k+1) D)
    (flat : A.card = D.card) (old : X ⊆ A) :
    IsLeast {m : ℕ | ∃ T : Roster, X ⊆ T ∧ serves n (k+1) T ∧ T.card = m}
      (D.card + (X \ D).card) := by
  obtain ⟨good,bound⟩ := kept_price lo early late flat old
  refine ⟨⟨D ∪ X,Finset.subset_union_right,good,?_⟩,?_⟩
  · have e : (D ∪ X) \ D = X \ D := by ext; simp
    rw [Nat.add_comm,←e]
    exact (Finset.card_sdiff_add_card_eq_card Finset.subset_union_left).symm
  · rintro _ ⟨T,keep,works,rfl⟩
    exact bound T keep works

#print axioms outside_count
#print axioms cheapest_extension
end PrimeWorkshop.Frontier
