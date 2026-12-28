import Fair
import Edition
namespace Columns
open TwoPages

def step (c x : Nat) := if x < c then 0 else 1

/-- Each headline needs a whole run of k ledgers through every row.
An interval class of size k or more has exactly this local property. -/
theorem two_runs {N k c : Nat} {f : Head} (pos : 0 < k) (l : k ≤ c) (r : c+k ≤ N)
    (same : ∀ x y, (x < c ↔ y < c) → f x = f y) : quiet N k f := by
  intro x hx
  by_cases firstRun : x < c
  · refine ⟨min x (c-k),by omega,by omega,by omega,?_⟩
    intro y a b
    apply same
    omega
  · refine ⟨min x (N-k),by omega,by omega,by omega,?_⟩
    intro y a b
    apply same
    omega

theorem papers {k : Nat} (pos : 0 < k) :
    quiet (2*k+1) k (fun t => first k (ledger k t)) ∧
    quiet (2*k+1) k (fun t => second k (ledger k t)) := by
  constructor
  · apply two_runs (c := k+1) pos (by omega) (by omega)
    intro x y h
    rw [(bands k x).1,(bands k y).1]
    split <;> split <;> omega
  · apply two_runs (c := k) pos (by omega) (by omega)
    intro x y h
    rw [(bands k x).2,(bands k y).2]
    split <;> split <;> omega

def isolates (N k q x : Nat) :=
  ∃ f : Nat → Head, (∀ j < q, quiet N k (f j)) ∧
    ∀ y < N, (∀ j < q, f j x = f j y) → y = x

theorem min_papers {N k q x : Nat} (two : 2 ≤ k) (enough : k ≤ N) (hx : x < N)
    (h : isolates N k q x) : 2 ≤ q := by
  obtain ⟨f,hf,only⟩ := h
  by_cases z : q = 0
  · have := only 0 (by omega) (by omega)
    have := only 1 (by omega) (by omega)
    omega
  obtain ⟨a,_,_,r,c⟩ := hf 0 (by omega) x hx
  by_cases few : q ≤ 1
  · have e : ∀ y, a ≤ y → y < a+k → y = x := by
      intro y l u
      apply only y (by omega)
      intro j o
      rw [show j=0 by omega]
      exact c y l u
    have ea := e a (by omega) (by omega)
    have eb := e (a+1) (by omega) (by omega)
    omega
  omega

theorem core {N k q x : Nat} (two : 2 ≤ k) (enough : k ≤ N) (hx : x < N) :
    isolates N k q x ↔ 2 ≤ q ∧ k ≤ x ∧ x+k < N := by
  constructor
  · intro a
    refine ⟨min_papers two enough hx a,?_⟩
    obtain ⟨f,hf,only⟩ := a
    have L : ∀ y, y < k → x < k → y=x := by
      intro y w edge
      apply only y (by omega)
      intro j hj
      obtain ⟨u,l,_,_,c⟩ := hf j hj 0 (by omega)
      exact (c x (by omega) (by omega)).symm.trans (c y (by omega) (by omega))
    have R : ∀ y, N ≤ y+k → y<N → N ≤ x+k → y=x := by
      intro y w n edge
      apply only y n
      intro j hj
      obtain ⟨u,_,b,m,c⟩ := hf j hj (N-1) (by omega)
      exact (c x (by omega) (by omega)).symm.trans (c y (by omega) (by omega))
    have l := L 0 (by omega)
    have m := L 1 (by omega)
    have r := R (N-1) (by omega) (by omega)
    have s := R (N-2) (by omega) (by omega)
    omega
  · rintro ⟨w,l,r⟩
    refine ⟨fun j => step (if j=0 then x else x+1),?_,?_⟩
    · intro j _
      have h : ∀ c, k ≤ c → c+k ≤ N → quiet N k (step c) := by
        intro c lc rc
        apply two_runs (c := c) (by omega) lc rc
        intro u v e
        unfold step
        split <;> split <;> omega
      apply h <;> split <;> omega
    · intro y _ same
      have a : step x x = step x y := same 0 (by omega)
      have b : step (x+1) x = step (x+1) y := same 1 (by omega)
      unfold step at *
      split at a <;> split at a <;> split at b <;> split at b <;> omega
end Columns
