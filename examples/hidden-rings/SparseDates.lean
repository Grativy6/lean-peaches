import Calendar

/- Use the sparsest periodic input, with one change every d gaps.
   The first k flags contain at most floor(k/d) changes. -/
noncomputable section
namespace SparseDates
open GapWord Actual Arithmetic Finset Calendar
variable {h k n d b : ℕ} {p : Word}

/-- Distinct hits must fall on different positive multiples of d. -/
theorem count (p : Word) (l : p.length=k) (pos : 0<d)
    (hits : ∀ i : Fin p.length, p.get i=true → d ∣ k-i.val) :
    changes p≤k/d := by
  let address := fun i : Fin p.length => (k-i.val)/d-1
  have image (i : Fin p.length) (a : i∈Slice.lit p.get) :
      d*((address i)+1)=k-i.val := by
    have z := hits i (Slice.member.mp a)
    have t := Nat.div_pos (Nat.le_of_dvd (by omega) z) pos
    unfold address
    rw [Nat.sub_add_cancel t,Nat.mul_div_cancel' z]
  have g : (Slice.lit p.get).card ≤ (range (k/d)).card := by
    apply card_le_card_of_injOn address
    · intro i e
      apply mem_range.mpr
      apply Nat.succ_le_iff.mp
      rw [Nat.le_div_iff_mul_le pos,Nat.mul_comm]
      exact (image i e).le.trans (Nat.sub_le _ _)
    intro i a j e eq
    have z := image i a
    have t := image j e
    rw [eq,t] at z
    exact Fin.ext (by omega)
  have eq := Actual.count p.get
  rw [List.ofFn_get] at eq
  rw [eq]
  rwa [card_range] at g

theorem before (pos : 0<d) (e : d∣h) (enough : k≤h) :
    changes ((List.ofFn (repeatBlock h d)).drop (h-k))≤k/d := by
  apply count _ (by rw [List.length_drop,List.length_ofFn];omega) pos
  intro i v
  rw [List.get_eq_getElem,List.getElem_drop,List.getElem_ofFn,repeatBlock,decide_eq_true_eq] at v
  have l := i.isLt.trans_eq (show ((List.ofFn (repeatBlock h d)).drop (h-k)).length=k by
    rw [List.length_drop,List.length_ofFn];omega)
  have u := Nat.dvd_sub e (Nat.dvd_of_mod_eq_zero v)
  change d ∣ h-(h-k+i.val) at u
  rwa [show h-(h-k+i.val)=k-i.val by omega] at u

theorem short (p : Word) (len : p.length=n)
    (s : changes (p.drop (n-k))≤b) (q : Word) (l : q.length=n)
    (a : record b (n-k) p=record b (n-k) q) : p=q := by
  obtain ⟨e,r⟩ := records.mp a
  have f := identified (by simp [l,len] : (p.drop (n-k)).length=(q.drop (n-k)).length) r s
  exact (List.take_append_drop (n-k) p).symm.trans (by rw [e,f,List.take_append_drop])

end SparseDates
