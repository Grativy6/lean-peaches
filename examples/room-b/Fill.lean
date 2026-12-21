import ArmFloor

/- Place m units among eligible histories with a per-history cap k.
   The set T is allowed to be empty. -/
namespace Fill
open GapWord Finset Masks
variable {N f : ℕ} {S T : Finset Word} {m k : ℕ}

def active (S : Finset Word) (x : Word → ℕ) := S.filter (fun p => x p≠0)

theorem distribute (sub : T⊆S) (le : m≤T.card*k) :
    ∃ x : Word → ℕ, (∑ p∈S, x p)=m ∧ (∀ p, x p≤k) ∧ active S x⊆T := by
  have room : m≤(T ×ˢ range k).card := by rw [card_product,card_range];exact le
  obtain ⟨U,g,c⟩ := exists_subset_card_eq room
  let x : Word → ℕ := fun p => (U.filter (fun q => q.1=p)).card
  refine ⟨x,?_,?_,?_⟩
  · have lives : ∀ v∈U, Prod.fst v∈S := fun _ h => sub (mem_product.mp (g h)).1
    have eq := sum_fiberwise_of_maps_to lives (fun _ => (1:ℕ))
    simpa only [x,sum_const,smul_eq_mul,mul_one,c] using eq
  · intro p
    have e : U.filter (fun q => q.1=p) ⊆ {p} ×ˢ range k := by
      intro v h
      obtain ⟨h,l⟩ := mem_filter.mp h
      exact mem_product.mpr ⟨mem_singleton.mpr l,(mem_product.mp (g h)).2⟩
    exact (card_le_card e).trans_eq (by rw [card_product,card_singleton,card_range,one_mul])
  intro p h
  have ne := (mem_filter.mp h).2
  obtain ⟨v,t⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
  obtain ⟨w,rfl⟩ := mem_filter.mp t
  exact (mem_product.mp (g w)).1

theorem pack (S : Finset Word) :
    ∃ x : Word → ℕ, (∑ p∈S, x p)=S.card ∧ (∀ p, x p≤3) ∧
      2*(active S x).card ≤ S.card + (if S.card=1 then 1 else 0) := by
  let n := if S.card=1 then 1 else S.card/2
  have l : n≤S.card := by unfold n;split <;> omega
  obtain ⟨T,s,c⟩ := exists_subset_card_eq l
  have q : S.card ≤ T.card*3 := by rw [c];unfold n;split <;> omega
  obtain ⟨x,h,b,u⟩ := distribute s q
  refine ⟨x,h,b,?_⟩
  have r := (card_le_card u).trans_eq c
  unfold n at r
  split_ifs at r ⊢ <;> omega

theorem choose_left (N : ℕ) :
    ∃ x : Word → ℕ, ∀ r f : ℕ,
      (∑ p∈fibre N r f, x p)=(fibre N r f).card ∧
      (∀ p∈fibre N r f, x p≤3) ∧
      2*(active (fibre N r f) x).card ≤ (fibre N r f).card +
        (if (fibre N r f).card=1 then 1 else 0) := by
  choose y total cap paid using fun r f => pack (fibre N r f)
  let x := fun p => y (GapWord.last p) (changes p) p
  refine ⟨x,fun r f => ?_⟩
  have e (p) (h : p∈fibre N r f) : x p=y r f p := by
    obtain ⟨_,i,j⟩ := (member _ _ _ _).mp h
    simp [x,i,j]
  have eq : active (fibre N r f) x=active (fibre N r f) (y r f) := by
    exact filter_congr fun p g => by rw [e p g]
  rw [eq]
  exact ⟨(sum_congr rfl e).trans (total r f),fun p g => (e p g).le.trans (cap _ _ _),paid r f⟩

end Fill
