import OrderSplit

noncomputable section
namespace Stripes.Density
open Polynomial Window.Settling

def tri (d : ℕ) := d*(d+1)/2

theorem tri_next (d : ℕ) : tri (d+1)=tri d+d+1 := by
  unfold tri
  rw [show (d+1)*(d+1+1) = d*(d+1)+2*(d+1) by ring,Nat.add_mul_div_left _ _ (by decide)]
  omega

theorem tri_mono {d h : ℕ} (le : d ≤ h) : tri d ≤ tri h :=
  Nat.div_le_div_right (Nat.mul_le_mul le (Nat.succ_le_succ le))

theorem root_values (k : ℕ) : surplus k 0 0=0 ∧ price k 0 0=vf k := by
  have e : disk k 0 0 = cleared k := by simp [disk,onDisk]
  have g : Layer (disk k 0 0) 0 k := by
    rw [e]
    obtain ⟨m,d⟩ := cleared_degree k
    exact ⟨_,by simp, (m.map _).ne_zero,(m.natDegree_map red).trans d⟩
  obtain ⟨u,v⟩ := (disk_layer k 0 0).unique g
  simp [surplus,price,u,v,rank]

/-- At each step surplus grows by at most one. Adjusted order
    grows by at most the previous surplus plus one. -/
theorem growth {a d : ℕ} (k : ℕ) (lo : a < 2^d) :
    surplus k a d ≤ d ∧ price k a d ≤ vf k+tri d := by
  induction d generalizing a with
  | zero =>
    rw [pow_zero] at lo
    rw [show a=0 by omega,(root_values k).1,(root_values k).2]
    simp [tri]
  | succ d ih =>
    rw [pow_succ] at lo
    rw [tri_next]
    by_cases h : a < 2^d
    · have b := ih h
      have c := budget k h
      dsimp only at c
      split at c <;> omega
    · let b := a-2^d
      have low : b < 2^d := by unfold b;omega
      have e := ih low
      have c := budget k low
      rw [show a=b+2^d by unfold b;omega]
      dsimp only at c
      split at c <;> omega

def weak (k a d : ℕ) := a ≤ k ∧ surplus k a d=0

theorem charge {k a d : ℕ} (lo : a < 2^d) (h : weak k a d) :
    price k a d = vf k+a := by
  obtain ⟨inside,empty⟩ := h
  exact (sample_floor lo inside).2 (by rw [expanded lo,empty,add_zero])

theorem weak_low {k a d : ℕ} (lo : a < 2^d) (h : weak k a d) : a ≤ tri d := by
  have e := (growth k lo).2
  rw [charge lo h] at e
  omega

theorem past_tri {d : ℕ} (start : 4 ≤ d) : tri (d+1) < 2^d := by
  induction d,start using Nat.le_induction with
  | base => decide
  | succ n le ih =>
    have big : n+2 ≤ tri (n+1) := by
      rw [tri_next];have h := tri_mono le
      have : tri 4=10 := by decide
      omega
    rw [tri_next (n+1),pow_succ]
    omega

/-- The right child can no longer be weak after four bits.
    If the sample disk is already a singleton, the price bound
    has no extra unit to pay. -/
theorem keep_left {a d : ℕ} (k : ℕ) (lo : a < 2^d) (start : 4 ≤ d) :
    surplus k a (d+1) ≤ surplus k a d ∧
    price k a (d+1) ≤ price k a d + surplus k a d := by
  have h := budget k lo
  dsimp only at h
  split at h
  · omega
  · rename_i nz
    have inK : a+2^d ≤ k := by
      have x := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp
        (show 1 ≤ (k-a)/2^d from Nat.one_le_iff_ne_zero.mpr nz)
      rw [one_mul] at x
      have := Nat.two_pow_pos d
      omega
    have positive : 0 < surplus k (a+2^d) (d+1) := by
      by_contra! bad
      have short := weak_low (k:=k) (by rw [pow_succ];omega : a+2^d<2^(d+1))
        ⟨inK,Nat.eq_zero_of_le_zero bad⟩
      have := past_tri start
      omega
    omega

theorem descend {k a d h : ℕ} (lo : a < 2^h) (start : 4 ≤ h)
    (le : h ≤ d) (notRich : surplus k a h ≤ 1) :
    surplus k a d ≤ 1 ∧ price k a d ≤ vf k+tri h+(d-h) := by
  induction d,le using Nat.le_induction with
  | base => simpa using And.intro notRich (growth k lo).2
  | succ n after ih =>
    have stride := keep_left k (lo.trans_le (Nat.pow_le_pow_right (by decide) after))
      (start.trans after)
    omega

theorem confined {k a d h : ℕ} (lo : a < 2^d) (small : tri d < 2^h) (start : 4 ≤ h)
    (lost : weak k a d) :
    a ≤ tri h+(d-h) ∨ (a < 2^h ∧ 2 ≤ surplus k a h) := by
  have bound := weak_low lo lost
  have short := bound.trans_lt small
  rcases le_total d h with e|e
  · exact Or.inl (by have := tri_mono e;omega)
  by_cases one : surplus k a h ≤ 1
  · have cap := (descend short start e one).2
    rw [charge lo lost] at cap
    omega
  · exact Or.inr ⟨short,by omega⟩

end Stripes.Density
