import Odd
namespace Gaps
open Bell Covers

def support (n : Nat) (xs : List Nat) := xs.Nodup ∧ ∀ j ∈ xs, j<n
def locates (n s : Nat) (xs : List Nat) (q : Nat) :=
  ∃ t, height t ≤ q ∧ ∀ i ∈ xs, ∀ j ∈ xs,
    logAt n (card s i) t = logAt n (card s j) t → i=j

/-- After removing the ordinary alternation, moving past one book
changes the answer of only that possible location. -/
def side (s i j : Nat) := decide (phase (card s j) i=1)
def total (s : Nat) (xs : List Nat) (i : Nat) := xs.countP (side s i)

theorem change (s i j : Nat) (ne : i≠j) : side s i j = side s (i+1) j := by
  unfold side phase card
  dsimp only
  split <;> split <;> first | rfl | omega

theorem slow {xs : List Nat} (d : xs.Nodup) (s i : Nat) :
    total s xs i ≤ total s xs (i+1)+1 ∧ total s xs (i+1) ≤ total s xs i+1 := by
  unfold total
  induction xs with
  | nil => simp
  | cons j ys ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp d
    rw [List.countP_cons,List.countP_cons]
    by_cases e : i=j
    · subst j
      have same : ys.countP (side s i) = ys.countP (side s (i+1)) := by
        apply List.countP_congr
        intro j mem
        rw [change s i j (fun e => no (e.symm ▸ mem))]
      rw [same]
      split <;> split <;> omega
    · rw [change s i j e]
      have := ih tail
      omega

theorem around {n : Nat} {xs : List Nat} (d : support n xs) (s : Nat) :
    total s xs n + total s xs 0 = xs.length := by
  have e : total s xs 0 = xs.countP (fun j => decide ¬side s n j = true) := by
    apply List.countP_congr
    intro j mem
    have w := d.2 j mem
    unfold side phase card
    simp only [decide_eq_true_eq]
    split <;> split <;> omega
  rw [e]
  exact (List.length_eq_countP_add_countP _).symm

def balanced (s : Nat) (xs : List Nat) (b i : Nat) :=
  total s xs i ≤ b ∧ xs.length ≤ total s xs i + b

theorem divide {n b : Nat} {xs : List Nat} (d : support n xs)
    (N : 0<n) (l : xs.length ≤ 2*b) (s : Nat) :
    ∃ i<n, balanced s xs b i := by
  apply Classical.byContradiction
  intro bad
  have none : ∀ i<n, ¬ balanced s xs b i := fun i u v => bad ⟨i,u,v⟩
  have z := around d s
  have h := none 0 N
  unfold balanced at *
  by_cases a : total s xs 0 ≤ b
  · have small (i : Nat) (le : i≤n) : total s xs i ≤ b := by
      induction i with
      | zero => exact a
      | succ i ih =>
        have := ih (by omega)
        have := none i le
        have := slow d.1 s i
        omega
    have := small n (by omega)
    omega
  · have large (i : Nat) (le : i≤n) : xs.length ≤ total s xs i+b := by
      induction i with
      | zero => omega
      | succ i ih =>
        have := ih (by omega)
        have := none i le
        have := slow d.1 s i
        omega
    have := large n (by omega)
    omega

theorem offset (s i j : Nat) :
    qty (card s j) i=1 ↔ (side s i j = true ↔ i%2=0) := by
  have h : (card s j).b<2 := Nat.mod_lt _ (by decide)
  rw [answer h]
  unfold side
  rw [decide_eq_true_eq]
  unfold phase
  split <;> omega

theorem actual {xs : List Nat} (s : Nat) (i : Nat)
    (b : Nat) (h : balanced s xs b i) :
    let p := fun j => decide (qty (card s j) i=1)
    (xs.filter p).length ≤ b ∧ (xs.filter (fun j => decide ¬p j=true)).length ≤ b := by
  intro p
  have sum := List.length_eq_countP_add_countP (l:=xs) p
  rw [← List.countP_eq_length_filter,← List.countP_eq_length_filter]
  unfold balanced total at h
  by_cases e : i%2=0
  · have same : xs.countP p = xs.countP (side s i) := by
      apply List.countP_congr
      intro j _
      simp [p,offset,e]
    omega
  · have same : xs.countP (fun j => decide ¬p j=true) = xs.countP (side s i) := by
      apply List.countP_congr
      intro j _
      simp [p,offset,e]
    omega

theorem retain {n : Nat} {xs : List Nat} (d : support n xs) (p : Nat → Bool) :
    support n (xs.filter p) := by
  exact ⟨List.Pairwise.filter _ d.1,fun i t => d.2 i (List.mem_filter.mp t).1⟩

theorem locate_iff {n s : Nat} {xs : List Nat} (N : 0<n) (d : support n xs) (q : Nat) :
    locates n s xs q ↔ xs.length ≤ 2^q := by
  constructor
  · rintro ⟨t,l,f⟩
    let code := fun j => logAt n (card s j) t
    have distinct : (xs.map code).Nodup := List.pairwise_map.mpr
      (List.Pairwise.imp_of_mem (fun a b ne eq => ne (f _ a _ b eq)) d.1)
    have sub : xs.map code ⊆ List.range (2^q) := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      exact List.mem_range.mpr (tree_range n t _ q l)
    simpa using distinct.length_le_of_subset sub
  · induction q generalizing xs with
    | zero =>
      intro l
      refine ⟨.leaf,Nat.le_refl _,?_⟩
      cases xs with
      | nil => simp
      | cons a t =>
        have e : t=[] := by simp at l;exact l
        simp [e]
    | succ q ih =>
      rw [Nat.pow_succ]
      intro l
      obtain ⟨i,hi,h⟩ := divide (b:=2^q) d N (by omega) s
      let p := fun j => decide (qty (card s j) i=1)
      have w := actual s i _ h
      obtain ⟨r,dr,g⟩ := ih (retain d p) w.1
      obtain ⟨l,dl,f⟩ := ih (retain d (fun j => decide ¬p j=true)) w.2
      refine ⟨.ask i l r,by simp only [height];omega,?_⟩
      intro a ha b hb eq
      simp only [logAt,hi,true_and] at eq
      split at eq <;> split at eq
      · exact g a (by simp [p, *]) b (by simp [p, *]) (by omega)
      · omega
      · omega
      · exact f a (by simp [p, *]) b (by simp [p, *]) (by omega)
end Gaps
