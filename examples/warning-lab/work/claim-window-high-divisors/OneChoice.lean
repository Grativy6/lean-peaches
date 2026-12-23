import FirstExit
noncomputable section
namespace Window.High
open Finset Window.Block Window.K Window.Warning

variable {u r k x n : ℕ}

def tail (k : ℕ) := (k+1-2^k.log2)/2

theorem identify (big : 9≤k) (odd : Odd k) :
    3≤k.log2 ∧ 0 < tail k ∧ 2*tail k≤2^k.log2 ∧ k=allowance k.log2 (tail k) := by
  obtain ⟨a,r,p,c,e⟩ := layout big odd
  have h : tail k=r := by unfold tail;unfold allowance at e;omega
  rw [h]
  exact ⟨a,p,c,e⟩

theorem normal_lane (big : 9≤k) (odd : Odd k) (ne : k≠11) :
    Lane k.log2 (tail k) := by
  obtain ⟨a,p,c,e⟩ := identify big odd
  refine ⟨a,p,c,?_⟩
  intro eq
  by_contra! h
  rw [eq,show k.log2=3 by omega] at e
  exact ne e

theorem reject_eleven (a : UpperTest 11 n) : False := by
  obtain ⟨x,e,h⟩ := unpack (r:=2) a (by decide)
  have bad := h.ends (by decide) (by decide)
  exact (by decide : ¬4≤Nat.log2 11) bad.1

theorem repack (e : k=allowance k.log2 r) (eq : n=row k.log2 x)
    (g : Later k.log2 r x) : UpperTest k n := by
  have ox := g.1.1
  unfold Later Qualifies at g
  rw [←e,←eq] at g
  rw [UpperTest,show n+1=2^k.log2*x by rw [eq,row_next _ ox.pos]]
  exact ⟨depth_of_form (Block.One.ofOdd ox) (by push_cast; rfl),g.2.1,g.1.2.2,g.2.2⟩

def selected (k : ℕ) := row k.log2 (choice k.log2 (tail k))

theorem UpperTest.only (big : 9≤k) (odd : Odd k) (a : UpperTest k n) :
    k≠11 ∧ n=selected k := by
  have ne : k≠11 := by rintro rfl;exact reject_eleven a
  obtain ⟨x,e,h⟩ := unpack a (identify big odd).2.2.2
  exact ⟨ne,by rw [e,h.forced (normal_lane big odd ne),selected]⟩

theorem test_equivalence (big : 9≤k) (odd : Odd k) :
    UpperTest k n ↔ k≠11 ∧ n=selected k ∧ n+1≤Nat.lcmUpto k ∧ n≠2*k+1 := by
  refine ⟨fun a => ⟨(a.only big odd).1,(a.only big odd).2,a.2.1,a.2.2.2⟩,?_⟩
  rintro ⟨ne,e,le,miss⟩
  have h := normal_lane big odd ne
  have eq := (identify big odd).2.2.2
  apply repack eq (show n=row k.log2 (choice k.log2 (tail k)) from e)
  apply (h.later_iff _).mpr
  refine ⟨rfl,?_,?_⟩
  · have pos := (h.valid (threshold k.log2 (tail k))).1.1.pos
    rw [e,selected,choice,row_next _ pos] at le
    rw [fits,←eq]
    exact le
  · rw [←eq,←show n=row k.log2 (choice k.log2 (tail k)) from e]
    exact miss

def fullDepth (k n : ℕ) := HasDepth (n+1) k.log2

theorem selected_depth (big : 9≤k) (odd : Odd k) (ne : k≠11) :
    fullDepth k (selected k) := by
  have h := normal_lane big odd ne
  have ox := (h.valid (threshold k.log2 (tail k))).1.1
  rw [fullDepth,selected,choice,row_next _ ox.pos]
  exact depth_of_form (Block.One.ofOdd ox) (by push_cast; rfl)

theorem check_one (big : 5≤k) (odd : Odd k) (n : ℕ) :
    Extra n k ∧ n≠2*k+1 ∧ fullDepth k n ↔
    9≤k ∧ k≠11 ∧ n=selected k ∧ 2*k+1<n ∧ n+1∣Nat.lcmUpto k ∧
    (along n k).2=2^((along n k).2).log2 := by
  constructor
  · rintro ⟨hit,late,v⟩
    have nine : 9≤k := by
      have := Nat.odd_iff.mp odd
      by_contra! small
      rcases (by omega : k=5 ∨ k=7) with rfl|rfl
      · exact late ((five_iff _).mp hit)
      · exact late ((seven_iff _).mp hit)
    obtain ⟨ne,e⟩ := (high_hit big odd hit late v).only nine odd
    have gt := lower_half _ _ hit
    have clear := high_divides big odd hit late v
    refine ⟨nine,ne,e,by omega,clear,?_⟩
    obtain ⟨_,b,p⟩ := (power_iff _ _).mp hit
    rw [along_exact];simp [p]
  · rintro ⟨nine,ne,e,gt,_,p⟩
    refine ⟨(power_iff _ _).mpr ⟨by omega,((along n k).2).log2,?_⟩,by omega,?_⟩
    · rw [along_exact] at p ⊢
      exact p
    · rw [e];exact selected_depth nine odd ne

end Window.High
