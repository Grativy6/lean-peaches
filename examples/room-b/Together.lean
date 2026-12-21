import Totals

/- Every realization with the first new step fixed still has a
   witness for every count. The surviving past can depend on the
   realization. No restriction on binary tags is used here. -/
noncomputable section
namespace Together
open GapWord Pattern Flow Hidden Earned Masks Finset TruePair Totals
variable {μ : Tree} {w : Rates} {N D f : ℕ}

def seen (μ : Tree) (N f : ℕ) :=
  ∃ p : Word, p.length=N ∧ changes p=f ∧ history μ p 3

theorem on_both (a : optimal w 0 N D) (h : Shows μ w) (p : Word) (l : p.length=N) :
    history μ p 3 ↔ 0<hc μ p ∧ 0<ch μ p := by
  rw [only,Bit.carried a h l,Bit.carried a h l];rfl

theorem paid (a : optimal w 0 N D) : D*w (N+2) (N+2)=1 := by
  rw [Copies.table a (by omega) _ le_rfl]
  simp

theorem bounded (a : optimal w 0 N D) (h : Shows μ w) (le : f≤N)
    (cap : ∀ p∈byCount N f, (D:ℝ)*hc μ p≤2 ∧ (D:ℝ)*ch μ p≤2) :
    seen μ N f := by
  by_contra no
  let S := byCount N f
  let X := fun p => (D:ℝ) * hc μ p
  let Y := fun p => (D:ℝ) * ch μ p
  have either (p : Word) (e : p∈S) : X p ≤ 0 ∨ Y p ≤ 0 := by
    obtain ⟨l,j⟩ := (by_count _ _ _).mp e
    by_contra! both
    exact no ⟨p,l,j,(on_both a h p l).mpr
      ⟨pos_of_mul_pos_right both.1 (Nat.cast_nonneg _),
       pos_of_mul_pos_right both.2 (Nat.cast_nonneg _)⟩⟩
  have small : ∀ p∈S, X p + Y p ≤ (2:ℝ) := by
    intro p e
    rcases either p e with x|y
    · exact add_le_of_nonpos_of_le x (cap p e).2
    exact add_le_of_le_of_nonpos (cap p e).1 y
  have total : (∑ p∈S, (X p+Y p))=∑ _p∈S, (2:ℝ) := by
    unfold X Y S
    rw [sum_add_distrib,← mul_sum,← mul_sum,hc_total h a.1.1,ch_total h a,
      mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by rw [paid a];norm_num
  obtain ⟨p,l,j,k⟩ := Dyadic.witness f le
  have e := (by_count _ _ _).mpr ⟨l,k⟩
  have eq := (sum_eq_sum_iff_of_le small).mp total p e
  have one : ways (GapWord.last (false::p)) (changes (false::p))=1 := by
    rw [GapWord.last,changes,j,k,Dyadic.diagonal]
  have x : X p=1 := by
    unfold X hc
    rw [unique_children h a.1.1 (false::p) one,weight,GapWord.last,List.length_cons,
      List.length_cons,l,paid a]
  rcases either p e with b|b <;> linarith only [x,eq,b]

theorem crowded (a : optimal w 0 N D) (h : Shows μ w) (le : f≤N) (no : ¬seen μ N f) :
    ∃ p ∈ byCount N f, 2 < D * hc μ p ∨ 2 < D * ch μ p := by
  by_contra! cap
  exact no (bounded a h le cap)

theorem at_every_count (a : optimal w 0 N D) (h : Shows μ w)
    (one : ∀ p : Word, p.length=N+1 → μ p=weight w p) (le : f≤N) : seen μ N f := by
  by_cases e : f=0
  · obtain ⟨p,l,_,g⟩ := Dyadic.witness f le
    exact ⟨p,l,g,required (w:=w) (D:=D) (by rwa [l]) h
      ((Ends.extreme p).mpr (.inl (g.trans e)))⟩
  apply bounded a h le
  intro p ep
  obtain ⟨l,s⟩ := (by_count _ _ _).mp ep
  have r : 0<GapWord.last p := by have := count_le p;omega
  have two (d : Bool) : D * μ (d::p)=2 := by
    have len : (d::p).length=N+1 := by simp [l]
    have pos : 0<GapWord.last (d::p) := by cases d <;> simp [GapWord.last,r]
    rw [one _ len,cylinder a.1.1,mul_add,Packets.child a len pos,Packets.child a len pos]
    norm_num
  constructor
  · rw [← two false]
    exact mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left (h.nonneg (false::false::p))).trans_eq (h.fork (false::p)).symm)
      (Nat.cast_nonneg _)
  rw [← two true]
  exact mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (h.nonneg (true::true::p))).trans_eq (h.fork (true::p)).symm)
    (Nat.cast_nonneg _)

end Together
