import ReflectedFourth

noncomputable section
namespace Stripes.Reflection
open Run Frequency Density Window.Settling Finset
open scoped Classical

variable {a n p k l d e u v b x y : ℕ}

def losing (a d : ℕ) := (range (2^d)).filter (fun k => loss (cleared k) a d=2)
def portion (a d e u : ℕ) := (losing a d).filter (fun k => k%2^e=u)
def extensions (d e u : ℕ) := (range (2^d)).filter (fun k => k%2^e=u)

theorem extension_count (low : u < 2^e) (le : e ≤ d) :
    (extensions d e u).card=2^(d-e) := by
  have eq : extensions d e u=(range (2^(d-e))).image (fun i => u+2^e*i) := by
    ext k
    simp only [extensions,mem_filter,mem_range,mem_image]
    have split := Nat.pow_sub_mul_pow 2 le
    constructor
    · rintro ⟨small,rem⟩
      refine ⟨k/2^e,(Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rwa [split]),?_⟩
      rw [← rem,Nat.mod_add_div]
    · rintro ⟨i,hi,rfl⟩
      have bound := Nat.mul_le_mul_left (2^e) hi
      rw [Nat.mul_succ,mul_comm (2^e) (2^(d-e)),split] at bound
      exact ⟨by omega,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt low]⟩
  rw [eq,card_image_of_injective,card_range]
  intro i j heq
  exact Nat.mul_left_cancel (Nat.two_pow_pos _) (Nat.add_left_cancel heq)

theorem partition (row : Joined a n d e u v) :
    (losing a d).card=(portion a d e u).card+(portion a d e v).card := by
  have eq : losing a d=portion a d e u ∪ portion a d e v := by
    ext k
    simp only [portion,mem_union,mem_filter]
    constructor
    · intro hit
      have known : k%2^e=u ∨ k%2^e=v := by
        by_contra! out
        have : loss (cleared k) a d=2 := (mem_filter.mp hit).2
        have z := row.off (k:=k) row.lo (by omega)
        omega
      exact known.imp (fun h => ⟨hit,h⟩) (fun h => ⟨hit,h⟩)
    · exact fun h => h.elim And.left And.left
  have sep : Disjoint (portion a d e u) (portion a d e v) := by
    apply disjoint_left.mpr
    intro k left right
    have h := parity_of_word row.left.1 (mem_filter.mp left).2
    have := parity_of_word row.right.1 (mem_filter.mp right).2
    omega
  rw [eq,card_union_of_disjoint sep]

theorem full_count (old : 4 ≤ d) (small : u < 2^e) (w : e=d-1)
    (all : ∀ k, k%2^e=u → loss (cleared k) a d=2) :
    (portion a d e u).card=2 := by
  have eq : portion a d e u=extensions d e u := by
    ext k
    simp only [portion,extensions,losing,mem_filter,mem_range]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,all k h.2⟩,h.2⟩⟩
  rw [eq,extension_count small (by omega),show d-e=1 by omega,pow_one]

theorem three_count (old : 4 ≤ d) (small : u < 2^e) (w : e=d-2)
    (exception : Fourth a d e u x) : (portion a d e u).card=3 := by
  have eq : portion a d e u=(extensions d e u).erase x := by
    ext k
    simp only [portion,extensions,losing,mem_filter,mem_erase,mem_range]
    constructor
    · rintro ⟨⟨lo,hit⟩,rem⟩
      rw [(exception.test k rem).1,Nat.mod_eq_of_lt lo] at hit
      exact ⟨by split at hit <;> omega,lo,rem⟩
    · rintro ⟨ne,lo,rem⟩
      exact ⟨⟨lo,by rw [(exception.test k rem).1,Nat.mod_eq_of_lt lo,ite_eq_right ne]⟩,rem⟩
  have inside : x ∈ extensions d e u := mem_filter.mpr ⟨mem_range.mpr exception.bound,exception.low⟩
  rw [eq,card_erase_of_mem inside,extension_count small (by omega),show d-e=2 by omega]
  decide

/-- The two nonzero possibilities have exactly four or six words at
    the depth of the split. Each parity supplies half of them. -/
theorem count (g : Shape a n p) (row : Joined a n d e u v) :
    (e=d-1 ∧ (portion a d e u).card=2 ∧ (portion a d e v).card=2 ∧ (losing a d).card=4) ∨
    (e=d-2 ∧ (portion a d e u).card=3 ∧ (portion a d e v).card=3 ∧ (losing a d).card=6) := by
  have eq := partition row
  rcases row.same_parities g with ⟨w,all⟩|⟨w,_,_,left,right,_⟩
  · have uSize := full_count row.start row.left.1.2.1 w (fun k h => all k (Or.inl h))
    have vSize := full_count row.start row.right.1.2.1 w (fun k h => all k (Or.inr h))
    exact Or.inl ⟨w,uSize,vSize,by omega⟩
  · have uSize := three_count row.start row.left.1.2.1 w left
    have vSize := three_count row.start row.right.1.2.1 w right
    exact Or.inr ⟨w,uSize,vSize,by omega⟩

end Stripes.Reflection
