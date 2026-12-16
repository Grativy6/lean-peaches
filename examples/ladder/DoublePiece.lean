import Assembly

namespace Ladder
open ExactCut Mixed Finset

def ordered (S : Finset ℕ) := (S ×ˢ S).filter (fun p => p.1 ≤ p.2)
def twice (m : ℕ) (p : ℕ × ℕ) : Multiset ℕ := (eight m p.1 ++ eight m p.2 : List ℕ)

theorem sorted_pair {S : Finset ℕ} {a b : ℕ} :
    (a,b) ∈ ordered S ↔ (a ∈ S ∧ b ∈ S) ∧ a ≤ b := by simp [ordered]

theorem order_count (S : Finset ℕ) :
    2*(ordered S).card = S.card*S.card + S.card := by
  let f := fun p : ℕ × ℕ => (p.2,p.1)
  have inj : Function.Injective f := by
    rintro ⟨x,y⟩ ⟨a,b⟩ h
    simp [f] at h
    exact Prod.ext h.2 h.1
  let U := (ordered S).image f
  have mem (x y : ℕ) : (x,y) ∈ U ↔ (x ∈ S ∧ y ∈ S) ∧ y ≤ x := by
    unfold U
    rw [mem_image]
    constructor
    · rintro ⟨⟨a,b⟩,p,eq⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (b,a) = (x,y) from eq)
      rw [sorted_pair] at p
      exact ⟨p.1.symm,p.2⟩
    rintro ⟨h,l⟩
    exact ⟨(y,x),sorted_pair.mpr ⟨h.symm,l⟩,rfl⟩
  have full : ordered S ∪ U = S ×ˢ S := by
    ext ⟨a,b⟩
    rw [mem_union,mem,sorted_pair,mem_product]
    rcases le_total a b with h|h <;> tauto
  have diag : ordered S ∩ U = S.image (fun x => (x,x)) := by
    ext ⟨a,b⟩
    rw [mem_inter,mem,sorted_pair,mem_image]
    constructor
    · rintro ⟨p,q⟩
      exact ⟨a,p.1.1,Prod.ext rfl (le_antisymm p.2 q.2)⟩
    rintro ⟨x,h,eq⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨⟨⟨h,h⟩,le_rfl⟩,⟨⟨h,h⟩,le_rfl⟩⟩
  have eq := card_union_add_card_inter (ordered S) U
  rw [full,diag,card_image_of_injective _ (by intro x y h;exact (Prod.mk.inj h).1),
    card_product,show U.card = (ordered S).card from card_image_of_injective _ inj] at eq
  omega

theorem no_landmarks {m i j k : ℕ} (hm : 4 ≤ m) :
    spareList m (clean m i j k) = [] := by
  by_contra h
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨a,b⟩ := listed.mp hx
  exact off_grid (by omega) b (in_clean a)

theorem read_back {m i j k : ℕ} (hm : 4 ≤ m) (zs : List ℕ) (ok : ∀ x ∈ zs, extra m x) :
    (spareList m (pieces m i j k zs)).Perm zs := by
  rw [List.perm_iff_count]
  intro x
  by_cases h : extra m x
  · rw [count_spare h,takeaway x (off_grid (by omega) h)]
  rw [List.count_eq_zero.mpr (fun a => h (listed.mp a).2),List.count_eq_zero.mpr (fun a => h (ok _ a))]

theorem two_again {m x y : ℕ} (hm : 4 ≤ m) (hx : extra m x) (hy : extra m y) :
    (spareList m (eight m x ++ eight m y)).Perm [x,y] := by
  have h := read_back (i:=0) (j:=0) (k:=0) hm [x,y] (by simp [hx,hy])
  simpa [pieces,clean,times,blocks] using h

theorem inject {m : ℕ} (hm : 4 ≤ m) :
    Set.InjOn (twice m) ↑(ordered (others m)) := by
  rintro ⟨x,y⟩ p ⟨a,b⟩ q e
  obtain ⟨⟨x1,y1⟩,xy⟩ := sorted_pair.mp p
  obtain ⟨⟨a1,b1⟩,ab⟩ := sorted_pair.mp q
  have t : (eight m x ++ eight m y).Perm (eight m a ++ eight m b) := Multiset.coe_eq_coe.mp e
  have f : (spareList m (eight m x ++ eight m y)).Perm (spareList m (eight m a ++ eight m b)) :=
    t.filter _
  have pair := (two_again hm (in_others.mp x1) (in_others.mp y1)).symm.trans
    (f.trans (two_again hm (in_others.mp a1) (in_others.mp b1)))
  have u := pair.mem_iff.mp (show x ∈ [x,y] by simp)
  have v := pair.mem_iff.mp (show y ∈ [x,y] by simp)
  have r := pair.mem_iff.mpr (show a ∈ [a,b] by simp)
  have s := pair.mem_iff.mpr (show b ∈ [a,b] by simp)
  simp at u v r s
  exact Prod.ext (by omega) (by omega)
end Ladder
