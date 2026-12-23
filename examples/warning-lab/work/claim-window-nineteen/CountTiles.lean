import SquareDigit
namespace Window.Nineteen
open Finset Classical
noncomputable section

def group (n : ℕ) (p : ℕ → Prop) := (range n).filter p
theorem item {n x : ℕ} {p : ℕ → Prop} : x∈group n p ↔ x<n ∧ p x := by
  simp [group]
def tally (n : ℕ) (p : ℕ → Prop) := (group n p).card

theorem same_tally {m : ℕ} {P Q : ℕ → Prop} (h : ∀ x, x<m → (P x ↔ Q x)) :
    tally m P=tally m Q :=
  congrArg Finset.card (filter_congr (fun _ mem => h _ (mem_range.mp mem)))

theorem separate (m : ℕ) (P Q : ℕ → Prop) (apart : ∀ x, P x → ¬Q x) :
    tally m (fun x => P x ∨ Q x)=tally m P+tally m Q := by
  have eq : group m (fun x => P x ∨ Q x)=group m P ∪ group m Q := by
    ext x
    simp only [item,mem_union,and_or_left]
  unfold tally
  rw [eq,card_union_of_disjoint]
  exact disjoint_left.mpr (fun x p q => apart x (item.mp p).2 (item.mp q).2)

theorem tile (m n : ℕ) (h : 0<m) (P Q : ℕ → Prop) :
    tally (m*n) (fun x => P (x%m) ∧ Q (x/m))=tally m P*tally n Q := by
  unfold tally
  rw [←card_product]
  apply card_bij (fun x _ => (x%m,x/m))
  · intro x hx
    obtain ⟨small,p,q⟩ := item.mp hx
    have div : x/m<n := (Nat.div_lt_iff_lt_mul h).mpr
      (small.trans_eq (Nat.mul_comm _ _))
    exact mem_product.mpr ⟨item.mpr ⟨Nat.mod_lt _ h,p⟩,
      item.mpr ⟨div,q⟩⟩
  · intro x _ y _ same
    obtain ⟨r,s⟩ := Prod.mk.inj same
    calc
      x = x%m+m*(x/m) := (Nat.mod_add_div _ _).symm
      _ = y := by rw [r,s,Nat.mod_add_div]
  · rintro ⟨i,j⟩ both
    obtain ⟨left,right⟩ := mem_product.mp both
    obtain ⟨low,p⟩ := item.mp left
    obtain ⟨high,q⟩ := item.mp right
    have a : i<m := low
    have r : (i+m*j)%m=i := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a]
    have s : (i+m*j)/m=j := by rw [Nat.add_mul_div_left _ _ h,Nat.div_eq_of_lt a,zero_add]
    have u : i+m*j<m*n := by
      rw [mul_comm m n,←Nat.div_lt_iff_lt_mul h,s]
      exact high
    refine ⟨_,item.mpr ⟨u,?_⟩,?_⟩
    · rw [r,s]
      exact ⟨p,q⟩
    · simp [r,s]

theorem by_digit (m n : ℕ) (h : 0<m) (P : ℕ → Prop) :
    tally (m*n) (fun x => P (x%m))=tally m P*n := by
  have all : tally n (fun _ => True)=n := by
    have g : group n (fun _ => True)=range n := by ext;simp [item]
    rw [tally,g,card_range]
  simpa only [and_true,all] using tile m n h P (fun _ => True)

theorem only_one {a m : ℕ} (small : a<m) : tally m (fun i => i=a)=1 := by
  have eq : group m (fun i => i=a)={a} := by
    ext i
    simp only [item,mem_singleton]
    omega
  rw [tally,eq,card_singleton]

theorem one_tile (m n a : ℕ) (h : a<m) (P : ℕ → Prop) :
    tally (m*n) (fun x => x%m=a ∧ P (x/m)) = tally n P := by
  rw [tile m n (by omega) (fun i => i=a) P,only_one h,one_mul]

theorem set_count {m : ℕ} (s : Finset ℕ) (small : ∀ i∈s,i<m) :
    tally m (fun x => x ∈ s) = s.card := by
  unfold tally
  congr 1
  ext i
  simp only [item]
  exact and_iff_right_of_imp (small i)

end
end Window.Nineteen
