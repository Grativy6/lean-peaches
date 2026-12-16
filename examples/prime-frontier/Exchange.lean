import Support

/-! What would let us recover every minimum list from the reduced search? -/
namespace PrimeWorkshop.Frontier

variable {n k p : ℕ} {S D : Roster}

def wider (n p q : ℕ) := q.Prime ∧
  ∀ i, inside n i → p ∣ Nat.choose n i → q ∣ Nat.choose n i

theorem essential (ok : best n k D) (mem : p ∈ D) : p.Prime := by
  by_contra fail
  have cheap : serves n k (D.erase p) := by
    intro I hi bad
    obtain ⟨r,hr,pr,d⟩ := ok.1 I hi bad
    exact ⟨r,Finset.mem_erase.mpr ⟨by rintro rfl;contradiction,hr⟩,pr,d⟩
  exact (Finset.card_erase_lt_of_mem mem).not_ge (ok.2 _ cheap)

/-- The replacement cannot already be present, since then we would
have solved the original problem with fewer primes. -/
theorem exchange {q : ℕ} (ok : best n k D) (mem : p ∈ D)
    (sup : wider n p q) : q ∉ D.erase p ∧ best n k (insert q (D.erase p)) := by
  have good : serves n k (insert q (D.erase p)) := by
    intro I hi bad
    obtain ⟨r,hr,pr,d⟩ := ok.1 _ hi bad
    by_cases e : r = p
    · subst r
      exact ⟨q,Finset.mem_insert_self ..,sup.1,(common ..).mpr fun i h =>
        sup.2 _ (hi.2 i h) ((common ..).mp d _ h)⟩
    exact ⟨r,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨e,hr⟩),pr,d⟩
  have fresh : q ∉ D.erase p := by
    intro h
    rw [Finset.insert_eq_of_mem h] at good
    exact (Finset.card_erase_lt_of_mem mem).not_ge (ok.2 _ good)
  exact ⟨fresh,good,by rw [Finset.card_insert_of_notMem fresh,Finset.card_erase_add_one mem]
                       exact ok.2⟩

/-- Begin with *all* reduced minima. Undo one dominance replacement at
a time, retaining the proposed roster exactly when it serves. -/
inductive recovered (n k : ℕ) (S : Roster) : Roster → Prop
  | seed {E} : bestIn n k S E → recovered n k S E
  | swap {E p q} : recovered n k S E → q ∈ E → q ∈ S → p ∉ S → wider n p q →
      serves n k (insert p (E.erase q)) → recovered n k S (insert p (E.erase q))

theorem recovered_sound (red : reduction n S) (made : recovered n k S D) : best n k D := by
  induction made with
  | seed ok => exact unrestricted red ok
  | @swap E p q _ hq _ _ _ good ih =>
    refine ⟨good,fun A ok => ?_⟩
    exact Finset.card_insert_le .. |>.trans ((Finset.card_erase_add_one hq).le.trans (ih.2 A ok))

theorem recovered_all {D : Roster} (red : reduction n S) (ok : best n k D) : recovered n k S D := by
  by_cases sub : D ⊆ S
  · exact .seed ⟨sub,ok.1,fun _ _ => ok.2 _⟩
  obtain ⟨p,mem,out⟩ := Finset.not_subset.mp sub
  obtain ⟨q,inS,pr,sup⟩ := red p (essential ok mem)
  obtain ⟨fresh,next⟩ := exchange (q:=q) ok mem ⟨pr,sup⟩
  have restore : insert p ((insert q (D.erase p)).erase q) = D := by
    rw [Finset.erase_insert fresh,Finset.insert_erase mem]
  have made := recovered_all red next
  have good : serves n k (insert p ((insert q (D.erase p)).erase q)) := by
    rw [restore]
    exact ok.1
  have new := recovered.swap made (Finset.mem_insert_self ..) inS out ⟨pr,sup⟩ good
  rwa [restore] at new
termination_by (D \ S).card
decreasing_by
  have e : insert q (D.erase p) \ S = (D \ S).erase p := by
    ext i
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase]
    grind
  rw [e]
  exact Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨mem,out⟩)

theorem recovery (red : reduction n S) : recovered n k S D ↔ best n k D :=
  ⟨recovered_sound red,recovered_all red⟩

end PrimeWorkshop.Frontier
