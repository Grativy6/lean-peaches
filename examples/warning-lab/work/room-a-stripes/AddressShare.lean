import AssignedWord

noncomputable section
namespace Stripes.Locator
open Run Reflection Frequency Finset
open scoped Classical

variable {a n p k b d e u v t : ℕ}

/-- Every valid n,p gets one residue per parity among n-1 low
    bits. This set includes allowances that do not reach a seed. -/
def assignedWords (n p t : ℕ) := (range (2^t)).filter (fun k => Assigned k n p)

theorem coarse_words (g : Shape a n p) (row : Joined a n d e u v) :
    n-1 ≤ e ∧ Paired a (n-1) (u%2^(n-1)) (v%2^(n-1)) ∧
      u%2^(n-1)≠v%2^(n-1) := by
  have le : n-1 ≤ e := by have := row.width;have := row.late;omega
  refine ⟨le,row.paired.words le,?_⟩
  intro same
  have above : 1 ≤ n-1 := by have := g.length;have := g.gap;omega
  have := parity_of_mod above same
  have := row.left.1.2.2.1
  have := row.right.1.2.2.1
  omega

theorem roster (g : Shape a n p) (row : Joined a n d e u v) (t : ℕ) :
    assignedWords n p t =
      extensions t (n-1) (u%2^(n-1)) ∪ extensions t (n-1) (v%2^(n-1)) := by
  ext x
  simp only [assignedWords,extensions,mem_union,mem_filter,word_iff g row]
  exact and_or_left

theorem assigned_count (g : Shape a n p) (le : n-1 ≤ t) :
    (assignedWords n p t).card=2*2^(t-(n-1)) := by
  obtain ⟨d,e,u,v,row⟩ := joined g
  have different := (coarse_words g row).2.2
  have disjoint : Disjoint (extensions t (n-1) (u%2^(n-1)))
      (extensions t (n-1) (v%2^(n-1))) := by
    apply disjoint_left.mpr
    intro k first second
    exact different ((mem_filter.mp first).2.symm.trans (mem_filter.mp second).2)
  rw [roster g row,card_union_of_disjoint disjoint,
    extension_count (Nat.mod_lt u (Nat.two_pow_pos _)) le,
    extension_count (Nat.mod_lt v (Nat.two_pow_pos _)) le,two_mul]

theorem lengths (g : Shape a n p) (h : Shape a d e) : n=d ∧ p=e := by
  have nlt := g.depth_bound h.size.2.1
  have dlt := h.depth_bound g.size.2.1
  have eq := le_antisymm nlt dlt
  have equal : 2^p=2^e := by have := g.form;have v := h.form;rw [eq] at *;omega
  exact ⟨eq,(Nat.pow_right_injective (by decide : 1 < 2)) equal⟩

theorem chose_place (g : Shape a n p) (big : 2 ≤ k) :
    Assigned k n p ↔ place k=a := by
  constructor
  · rintro ⟨low,high⟩
    rw [place,Run.address,low,high]
    have := g.form
    omega
  · intro same
    have h := shape big
    rw [same] at h
    exact (lengths h g).symm

/-- No two distinct addresses in the family can charge the same
    allowance. The statement covers the whole ending of each loss. -/
theorem distinct_words {a' n' p' d' : ℕ}
    (g : Shape a n p) (h : Shape a' n' p') (different : a ≠ a')
    (old : a < 2^d) (other : a' < 2^d') (k : ℕ) :
    ¬(k%2^d ∈ losing a d ∧ k%2^d' ∈ losing a' d') := by
  rintro ⟨left,right⟩
  have go {x m q j : ℕ} (one : Shape x m q) (lo : x < 2^j)
      (mem : k%2^j ∈ losing x j) : Seed k x j := by
    have hit : loss (Window.Settling.cleared (k%2^j)) x j=2 := (mem_filter.mp mem).2
    have seed := (necessary one lo (k:=k%2^j) (by omega)).1
    exact (Reflection.same_place one seed (Nat.mod_mod _ _)).1
  exact different (unique g (go g old left) h (go h other right)).2.2.1

end Stripes.Locator
