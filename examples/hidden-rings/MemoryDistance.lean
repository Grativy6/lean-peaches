import Precision

/- The same number appears in two different experiments: the
   number of flags separating two repeated inputs and the number
   of dates needed to force detection, including the terminal date.
   For H>4 both distance witnesses can themselves be mixed. -/
namespace MemoryDistance
open Alias RingJob RingDistance Selection OddPeriod Precision Slice Finset
variable {h : ℕ} [NeZero h] {n D b : ℕ} {w : Pattern.Rates}

omit [NeZero h] in
theorem space (l : 4<h) (c : ¬Nat.Prime h) : 3≤longest h := by
  obtain ⟨a,r,d,_⟩ := maximum (by omega) c
  by_contra! fail
  have e : longest h=2 := by omega
  have small := Nat.minFac_le_of_dvd a d
  have v := product h
  rw [e] at small v
  omega

theorem witness (l : 4<h) (comp : ¬Nat.Prime h) :
    ∃ x y : Word h, bad x ∧ bad y ∧ x≠y ∧ distance x y=h.minFac := by
  let d := longest h
  let p := h.minFac
  have ld : 3≤d := space l comp
  have lp : 2≤p := (Nat.minFac_prime (by omega : h≠1)).two_le
  have len : h=p*d := (product h).symm
  let x := RepeatWord.word h d 1
  let y := RepeatWord.word h d 2
  have a : bad x := by
    have z : p≤(sym x).card := RepeatWord.copies len (by omega) 1
    refine ⟨RepeatWord.valid len (by omega) (by decide) (by omega),fun t => ?_⟩
    rw [(free_iff _).mp t] at z
    omega
  have m : bad y := by
    have z : p≤(sym y).card := RepeatWord.copies len (by omega) 2
    refine ⟨RepeatWord.valid len (by omega) (by decide) (by omega),fun t => ?_⟩
    rw [(free_iff _).mp t] at z
    omega
  have sub : lit x ⊆ lit y := by
    intro i g
    simp only [Slice.member,x,y,RepeatWord.word,decide_eq_true_eq] at g ⊢
    omega
  have eq : errors x y=lit y \ lit x := by
    ext i
    rw [miss,mem_sdiff,Slice.member,Slice.member]
    have w : x i=true → y i=true := fun g => Slice.member.mp (sub (Slice.member.mpr g))
    cases e : x i <;> cases f : y i <;> simp [e,f] at w ⊢
  have s : (lit x).card=p*1 := RepeatWord.size len (by omega)
  have u : (lit y).card=p*2 := RepeatWord.size len (by omega)
  have ne : x≠y := by intro g; rw [g,u] at s;omega
  refine ⟨x,y,a,m,ne,?_⟩
  rw [distance,eq,card_sdiff_of_subset sub,u,s]
  change p*2-p*1=p
  omega

theorem same_threshold (a : TwoEnds.present w (n+1) D) (l : 4<n+2)
    (c : ¬Nat.Prime (n+2)) :
    (∀ j, j≤n → ¬DatePrice.feasible n j b w D) ↔
    ∃ x y : Word (n+2), bad x ∧ bad y ∧ x≠y ∧ distance x y≤b+2 := by
  rw [Precision.detects a c]
  constructor
  · intro g
    obtain ⟨x,y,u,v,z,m⟩ := witness l c
    exact ⟨x,y,u,v,z,m.le.trans g⟩
  rintro ⟨x,y,p,q,t,m⟩
  exact (Spacing.gap p.2 q.2 t).trans m

end MemoryDistance
