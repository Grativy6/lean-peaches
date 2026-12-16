import Decompose

/-! The catalogue consists of multisets. Two reorderings of a question
list count once. A second record would still have to use the same order. -/
namespace Mixed
open Finset

abbrev Triple := ℕ × ℕ × ℕ
def triples (g : ℕ) : Finset Triple :=
  (range (g+1) ×ˢ range (g+1) ×ˢ range (g+1)).filter (fun t => t.1 + t.2.1 + t.2.2 = g)

def others (m : ℕ) : Finset ℕ :=
  (Ico 2 m ∪ Ico (m+2) (2*m)) ∪ (Ico (2*m+2) (3*m) ∪ Ico (3*m+2) (4*m))

def normal (m : ℕ) (t : Triple) : Multiset ℕ := clean m t.1 t.2.1 t.2.2
def mixed (m : ℕ) (p : Triple × ℕ) : Multiset ℕ :=
  (clean m p.1.1 p.1.2.1 p.1.2.2 ++ eight m p.2 : List ℕ)

def catalogue (m g : ℕ) :=
  ((triples g).image (normal m)) ∪ (((triples (g-2)) ×ˢ others m).image (mixed m))

theorem in_triples {g i j k : ℕ} :
    (i,j,k) ∈ triples g ↔ i+j+k = g := by
  simp [triples]
  omega

theorem in_others {m x : ℕ} : x ∈ others m ↔ extra m x := by
  simp only [others,mem_union,mem_Ico,extra,low,high]

theorem count_others {m : ℕ} (hm : 3 ≤ m) : (others m).card = 4*m-8 := by
  unfold others
  rw [card_union_of_disjoint,card_union_of_disjoint,card_union_of_disjoint]
  · simp only [Nat.card_Ico];omega
  all_goals
    rw [disjoint_left]
    intro x p q
    simp only [mem_union,mem_Ico] at p q
    omega

theorem in_catalogue {m g : ℕ} (pos : 2 ≤ g) (xs : List ℕ) :
    (xs : Multiset ℕ) ∈ catalogue m g ↔ built m g xs := by
  rw [catalogue,mem_union,mem_image,mem_image]
  constructor
  · rintro (⟨⟨i,j,k⟩,h,e⟩|⟨⟨⟨i,j,k⟩,x⟩,h,e⟩)
    · exact Or.inl ⟨i,j,k,in_triples.mp h,(Multiset.coe_eq_coe.mp e).symm⟩
    rw [mem_product,in_triples,in_others] at h
    exact Or.inr ⟨i,j,k,x,h.2,by omega,(Multiset.coe_eq_coe.mp e).symm⟩
  rintro (⟨i,j,k,h,t⟩|⟨i,j,k,x,h,e,t⟩)
  · exact Or.inl ⟨(i,j,k),in_triples.mpr h,Multiset.coe_eq_coe.mpr t.symm⟩
  exact Or.inr ⟨((i,j,k),x),mem_product.mpr ⟨in_triples.mpr (by omega),in_others.mpr h⟩,
    Multiset.coe_eq_coe.mpr t.symm⟩

theorem distinct_clean {m : ℕ} (hm : 3 ≤ m) : Function.Injective (normal m) := by
  rintro ⟨i,j,k⟩ ⟨a,b,c⟩ e
  obtain ⟨rfl,rfl,rfl,_,_⟩ :=
    (clean_shape hm i j k).unique (clean_shape hm a b c) (Multiset.coe_eq_coe.mp e)
  rfl

theorem distinct_extra {m g : ℕ} (hm : 3 ≤ m) :
    Set.InjOn (mixed m) ↑(triples g ×ˢ others m) := by
  rintro ⟨⟨i,j,k⟩,x⟩ p ⟨⟨a,b,c⟩,y⟩ q eq
  have hx := in_others.mp (mem_product.mp p).2
  have t : (clean m i j k ++ eight m x).Perm (clean m a b c ++ eight m y) :=
    Multiset.coe_eq_coe.mp eq
  have mem := t.mem_iff.mp (show x ∈ clean m i j k ++ eight m x by simp [eight])
  have ne := off_grid hm hx
  have same : x=y := (List.mem_append.mp mem).elim
    (fun h => (ne (in_clean h)).elim) (fun h => (in_eight h).resolve_left ne)
  subst y
  rcases hx with l|r
  · obtain ⟨rfl,rfl,rfl,_,_⟩ := (with_low hm l i j k).unique (with_low hm l a b c) t
    rfl
  obtain ⟨rfl,rfl,rfl,_,_⟩ := (with_high hm r i j k).unique (with_high hm r a b c) t
  rfl

theorem no_mix {m g : ℕ} (hm : 3 ≤ m) :
    Disjoint ((triples g).image (normal m))
      (((triples (g-2)) ×ˢ others m).image (mixed m)) := by
  rw [disjoint_left]
  intro l p q
  obtain ⟨⟨i,j,k⟩,_,rfl⟩ := mem_image.mp p
  obtain ⟨⟨⟨a,b,c⟩,x⟩,inSet,eq⟩ := mem_image.mp q
  have hx := in_others.mp (mem_product.mp inSet).2
  have t : (clean m a b c ++ eight m x).Perm (clean m i j k) := Multiset.coe_eq_coe.mp eq
  exact off_grid hm hx (in_clean (t.mem_iff.mp (by simp [eight])))

theorem count {m : ℕ} (hm : 3 ≤ m) (g : ℕ) :
    (catalogue m g).card = (triples g).card + (triples (g-2)).card * (4*m-8) := by
  rw [catalogue,card_union_of_disjoint (no_mix hm),
    card_image_of_injective _ (distinct_clean hm),
    card_image_of_injOn (distinct_extra hm),card_product,count_others hm]
end Mixed
