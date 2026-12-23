import RunBorrow

noncomputable section
namespace Stripes.Run
open Center Frequency Seeds

variable {a n p k b e x y d : ℕ}

def Qualifies (k a p : ℕ) := a ≤ k ∧ High (moment a k 1) (target k a p)

theorem Shape.obtained (g : Shape a n p) (test : RowTest a) (parity : b < 2) :
    ∃ x, x%2=b ∧ Qualifies x a p ∧ High (moment a x 1) (target x a p+1) := by
  have big := g.size.2.2
  have gap := g.gap
  have upper : p < a := lt_of_lt_of_le Nat.lt_two_pow_self
    ((Nat.le_add_right _ 2).trans g.size.1)
  obtain ⟨x,lt,rem,hit⟩ := g.lift parity (3*a+p) (by omega)
  have le : a ≤ x := by
    by_contra! short
    exact test x short (hit.of_le (by omega))
  have low := (Nat.factorization_choose_le_log (n:=x) (p:=2) (k:=a)).trans_lt
    (Nat.log_lt_of_lt_pow (by omega) lt)
  have high : High (moment a x 1) (target x a p+1) := by
    apply hit.of_le
    unfold target level cost
    omega
  exact ⟨x,rem,⟨le,high.of_le (by omega)⟩,high⟩

theorem Shape.accept (g : Shape a n p) (test : RowTest a) (take : Qualifies x a p)
    (same : x%2^(width x a p)=y%2^(width x a p)) :
    cost x a=cost y a ∧ Qualifies y a p := by
  obtain ⟨price,positive⟩ := g.width_eq x
  have inside := g.inside test take.1 take.2
  have bill := equal_cost inside same
  have eq : target x a p=target y a p := by rw [target,target,level,level,bill]
  have close := (g.reflect (parity_of_mod positive same)).mpr same
  rw [price] at close
  have pay := close.add take.2
  rw [sub_add_cancel,eq] at pay
  rw [same] at inside
  exact ⟨bill,inside.trans (Nat.mod_le _ _),pay⟩

theorem Shape.compare (g : Shape a n p) (test : RowTest a)
    (one : Qualifies x a p) (two : Qualifies y a p) (same : x%2=y%2) :
    width x a p=width y a p := by
  have go {k l} (hk : Qualifies k a p) (hl : Qualifies l a p) (eq : k%2=l%2)
      (small : width k a p ≤ width l a p) : width k a p=width l a p := by
    have high := hl.2.of_le (by
      have := (g.width_eq k).1
      have := (g.width_eq l).1
      omega : target k a p ≤ target l a p)
    have rem := (g.reflect (e:=width k a p) eq).mp
      (by rw [(g.width_eq k).1];exact high.sub hk.2)
    have bill := (g.accept test hk rem).1
    rw [width,width,level,level,bill]
  rcases le_total (width x a p) (width y a p) with le|le
  · exact go one two same le
  · exact (go two one same.symm le).symm

theorem Shape.equivalent (g : Shape a n p) (test : RowTest a)
    (one : Qualifies x a p) (same : x%2=k%2) :
    Qualifies k a p ↔ x%2^(width x a p)=k%2^(width x a p) := by
  refine ⟨fun two => ?_,fun h => (g.accept test one h).2⟩
  have eq := g.compare test one two same
  apply (g.reflect same).mp
  have a := one.2
  have b := two.2
  rw [← (g.width_eq x).1] at a
  rw [← (g.width_eq k).1,← eq] at b
  exact b.sub a

theorem Shape.class_iff (g : Shape a n p) (test : RowTest a)
    (one : Qualifies x a p) (same : x%2=k%2) :
    Seed k a d ↔ d=level x a p ∧ x%2^(width x a p)=k%2^(width x a p) := by
  constructor
  · intro seed
    obtain ⟨le,eq,high⟩ := (g.criterion seed.1).mp seed
    have rem := (g.equivalent test one same).mp ⟨le,high⟩
    have bill := (g.accept test one rem).1
    exact ⟨by rwa [level,bill,← level],rem⟩
  · rintro ⟨rfl,rem⟩
    obtain ⟨bill,le,hit⟩ := g.accept test one rem
    exact (g.criterion (g.restrictions x).2.2).mpr ⟨le,by rw [level,level,bill],hit⟩

theorem Shape.half_loss (g : Shape a n p) (test : RowTest a) (one : Qualifies x a p)
    (more : High (moment a x 1) (target x a p+1))
    (same : k%2^(width x a p)=x%2^(width x a p))
    (apart : k%2^(width x a p+1)≠x%2^(width x a p+1)) :
    Stripes.loss (Window.Settling.cleared k) a (level x a p)=2 := by
  obtain ⟨bill,le,hit⟩ := g.accept test one same.symm
  have price : target k a p=target x a p := by rw [target,target,level,level,bill]
  have low := parity_of_mod (g.width_eq x).2 same
  have precise : Exact (moment a k 1) (target k a p) := by
    apply Moments.visible hit
    intro tooHigh
    apply apart
    apply (g.reflect low).mp
    rw [price] at tooHigh
    exact (more.sub tooHigh).of_le (by have := (g.width_eq x).1;omega)
  rw [show level x a p=level k a p by rw [level,level,bill]]
  exact g.direct le hit (Or.inr precise)

end Stripes.Run
