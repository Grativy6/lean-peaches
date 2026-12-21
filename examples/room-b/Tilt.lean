import TruePair

/- Move mass at one fork between two equal-clock parents. A sign
   persists on every descendant of either child. The perturbation has
   zero sum inside every observable cell, at every length. -/
noncomputable section
namespace Tilt
open GapWord Masks Finset Hidden
variable (p q : Word)

def spike (a u : Word) : ℝ := if u=a then 1 else 0
def sign (e : Bool) : ℝ := if e then 1 else -1

def bias : Word → ℝ
  | [] => 0
  | e::u => bias u + sign e * (spike p u - spike q u)

theorem untouched (len : p.length=q.length) (u : Word) (l : u.length≤p.length) :
    bias p q u=0 := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    simp only [List.length_cons] at l
    have hp : u ≠ p := fun e => by have := congrArg List.length e;omega
    have hq : u ≠ q := fun e => by have := congrArg List.length e;omega
    simp [bias,spike,hp,hq,ih (by omega)]

theorem three (len : p.length=q.length) (u : Word) :
    bias p q u = -1 ∨ bias p q u = 0 ∨ bias p q u = 1 := by
  induction u with
  | nil => exact .inr (.inl rfl)
  | cons b u ih =>
    by_cases e : u.length ≤ p.length
    · rw [bias,untouched p q len u e]
      cases b <;> unfold sign spike <;> split_ifs <;> norm_num
    have hp : u ≠ p := fun g => by have := congrArg List.length g;omega
    have hq : u ≠ q := fun g => by have := congrArg List.length g;omega
    simpa only [bias,spike,ite_eq_right hp,ite_eq_right hq,sub_self,mul_zero,add_zero] using ih

theorem sum_spike (S : Finset Word) :
    (∑ u ∈ S, spike p u) = if p∈S then 1 else 0 := by
  simp [spike]

theorem inherited (S : Finset Word) (link : p∈S ↔ q∈S) (b : Bool) :
    (∑ u ∈ S.image (List.cons b), bias p q u) = ∑ u ∈ S, bias p q u := by
  rw [sum_image (injective b).injOn]
  simp only [bias,sum_add_distrib,← mul_sum,sum_sub_distrib,sum_spike,link,sub_self,mul_zero,add_zero]

theorem count_zero (len : p.length=q.length) (view : clocks p = clocks q) (n f : ℕ) :
    (∑ u ∈ byCount n f, bias p q u) = 0 := by
  have link (n f) : p∈byCount n f ↔ q∈byCount n f := by
    simp only [by_count,len,show changes p=changes q from congrArg Prod.snd view]
  induction n generalizing f with
  | zero =>
    have zero (u : Word) (h : u∈byCount 0 f) : bias p q u=0 :=
      untouched p q len u (by rw [((by_count u _ _).mp h).1];omega)
    exact sum_eq_zero zero
  | succ n ih =>
    cases f with
    | zero =>
      have step : byCount (n+1) 0 = (byCount n 0).image (List.cons false) := by
        simp [Masks.zero,List.replicate_succ]
      rw [step,inherited p q _ (link _ _),ih]
    | succ f =>
      have dis : Disjoint ((byCount n (f+1)).image (List.cons false))
          ((byCount n f).image (List.cons true)) := by
        rw [disjoint_left]
        intro u l r
        obtain ⟨v,_,rfl⟩ := mem_image.mp l
        simp at r
      rw [Masks.split,sum_union dis,inherited p q _ (link _ _),inherited p q _ (link _ _),
        ih,ih,add_zero]

theorem invisible (len : p.length=q.length) (view : clocks p = clocks q)
    (n r f : ℕ) (l : r≤n) : (∑ u ∈ fibre n r f, bias p q u)=0 := by
  have link (n r f) : p∈fibre n r f ↔ q∈fibre n r f := by
    simp only [member,len,show last p=last q from congrArg Prod.fst view,
      show changes p=changes q from congrArg Prod.snd view]
  induction n generalizing r with
  | zero =>
    apply sum_eq_zero
    intro u h
    exact untouched p q len u (by rw [((member u _ _ _).mp h).1];omega)
  | succ n ih =>
    rcases eq_or_lt_of_le l with e|lt
    · subst r
      cases f with
      | zero =>
        have empty := number (n+1) (n+1) 0 le_rfl
        rw [Pattern.ways] at empty
        rw [card_eq_zero.mp empty,sum_empty]
      | succ f =>
        have rel : p∈byCount n f ↔ q∈byCount n f := by
          simp only [by_count,len,show changes p=changes q from congrArg Prod.snd view]
        rw [moving,inherited p q _ rel,count_zero p q len view]
    have lt' := Nat.le_of_lt_succ lt
    rw [holding n r f lt',inherited p q _ (link _ _ _),ih r lt']

end Tilt
