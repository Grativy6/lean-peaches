import Saturation

namespace Ladder
open Mixed ExactCut

variable {m n g k : ℕ} {xs : List ℕ}

theorem force_low (hm : 4 ≤ m) (even : m=2*n+2) (scale : g=(2*m-5)*k)
    (c : Checks m g xs) (few : endCount m xs + k ≤ g) (w : Packed m n k xs) :
    ∀ i < n, xs.count (m+2+2*i) = k ∧ xs.count (m+2+2*i+1) = 0 := by
  have ss := c.groups.ss
  have pin := w.v
  unfold endCount at few
  intro i
  induction i with
  | zero =>
    intro lt
    have h := (c.grid (m+1) le_rfl (by omega)).1
    unfold edge at h
    rw [show m+1+1 = m+2+2*0 by omega] at h
    have t := w.l 0 lt
    omega
  | succ i ih =>
    intro lt
    have h := (c.grid (m+2+2*i+1) (by omega) (by omega)).1
    unfold edge at h
    rw [show m+2+2*i+1+1 = m+2+2*(i+1) by omega] at h
    have p := (ih (by omega)).2
    have t := w.l (i+1) lt
    omega

theorem force_high (hm : 4 ≤ m) (even : m=2*n+2) (scale : g=(2*m-5)*k)
    (c : Checks m g xs) (few : endCount m xs + k ≤ g) (w : Packed m n k xs) :
    ∀ i < n, xs.count (2*m+3+2*i) = k ∧ xs.count (2*m+2+2*i) = 0 := by
  have nn := c.groups.nn
  have pin := w.u
  unfold endCount at few
  have reverse (j : ℕ) (lt : j<n) :
      xs.count (2*m+3+2*(n-1-j)) = k ∧ xs.count (2*m+2+2*(n-1-j)) = 0 := by
    induction j with
    | zero =>
      have h := (c.grid (2*m-2) (by omega) le_rfl).2.1
      unfold edge at h
      have z := w.h (n-1-0) (by omega)
      rw [show 2*m-2+m+1=2*m+3+2*(n-1-0) by omega,show 2*m-2+m+2=3*m by omega] at h
      rw [show 2*m+2+2*(n-1-0)+1=2*m+3+2*(n-1-0) by omega] at z
      omega
    | succ j ih =>
      let i := n-1-(j+1)
      have e : n-1-j=i+1 := by unfold i;omega
      have h := (c.grid (m+2+2*i) (by omega) (by omega)).2.1
      unfold edge at h
      rw [show m+2+2*i+m+1=2*m+3+2*i by omega,show m+2+2*i+m+2=2*m+2+2*(n-1-j) by omega] at h
      have p := (ih (by omega)).2
      have z := w.h i (by omega)
      rw [show 2*m+2+2*i+1=2*m+3+2*i by omega] at z
      change xs.count (2*m+3+2*i) = k ∧ xs.count (2*m+2+2*i) = 0
      omega
  intro i lt
  simpa only [show n-1-(n-1-i) = i by omega] using reverse (n-1-i) (by omega)

theorem strip_count (a n : ℕ) {x : ℕ} (mem : x ∈ strip a n) : (strip a n).count x = 1 := by
  induction n with
  | zero => simp [strip] at mem
  | succ n ih =>
    rw [strip,List.count_cons]
    by_cases h : a+2*n = x
    · have absent : x ∉ strip a n := by
        intro t
        obtain ⟨i,lt,p⟩ := (in_strip ..).mp t
        omega
      rw [List.count_eq_zero.mpr absent]
      simp [h]
    rw [strip,List.mem_cons] at mem
    simp [h,ih (mem.resolve_left (Ne.symm h))]

theorem side_count (even : m=2*n+2) {x : ℕ} (mem : x ∈ side m n) :
    (side m n).count x = 1 := by
  rw [side,List.count_append]
  rcases List.mem_append.mp mem with a|a
  · have absent : x ∉ strip (2*m+3) n := by
      intro b
      obtain ⟨i,l,e⟩ := (in_strip ..).mp a
      obtain ⟨j,h,d⟩ := (in_strip ..).mp b
      omega
    rw [strip_count _ _ a,List.count_eq_zero.mpr absent]
  have absent : x ∉ strip (m+2) n := by
    intro b
    obtain ⟨i,l,e⟩ := (in_strip ..).mp a
    obtain ⟨j,h,d⟩ := (in_strip ..).mp b
    omega
  rw [strip_count _ _ a,List.count_eq_zero.mpr absent]
end Ladder
