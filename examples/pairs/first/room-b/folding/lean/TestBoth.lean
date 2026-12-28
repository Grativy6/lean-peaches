import Folding

namespace UseBoth
open Stripes Stripes.Lifted Stripes.Reflection Stripes.Run Folding

variable {A n p d k l x y a b m r C D W E F V : Nat}

theorem step (p : Prefix A a n) (bit : r<2)
    (h : Row A (start a r) (rate a r) x C D W)
    (g : Row (A+2^n) (start a r) (rate a r) y E F V) :
    Step a n r x y W V ∧ (ends a n r x y W V ∧ Step a n r x y W V) := by
  have s := Fold.data p bit h g
  exact ⟨original_law a n r x y W V ⟨A,C,D,E,F,p,bit,h,g⟩,s,local_law a n r x y W V s⟩

theorem from_inputs (s : Shape A n p) (fit : A<2^d) : Fold.realFacts A d ∧ Fold.realBoard A d := by
  obtain ⟨u,v⟩ := Fold.build s fit
  exact ⟨⟨u,v⟩,(both_law A d _ _ _ _ u).mpr v⟩

theorem named (s : Shape A n p) (fit : A<2^d) : Fold.realBoard A d :=
  split_law A n p d _ _ _ _ s fit ⟨rfl,rfl,rfl,rfl⟩

theorem match_at (e : Fold.code a 0 x) (o : Fold.code b 1 y)
    (lo : 4≤d) (hi : d≤Fold.last a b) :
    (Stripes.Frequency.Seed x 10 d ↔ Stripes.Frequency.Seed y 10 d) ∧
    Fold.lossAt 10 d x=Fold.lossAt 10 d y ∧ (Fold.right 10 d x=3 ↔ Fold.right 10 d y=3) := by
  obtain ⟨fit,⟨n,p,s⟩,pair⟩ := (center_law a b x y 10 d e o).mpr ⟨rfl,lo,hi⟩
  obtain ⟨same,l,r⟩ := (from_inputs s fit).2 x y pair
  exact ⟨⟨fun h => ⟨fit,same.mp h.2⟩,fun h => ⟨fit,same.mpr h.2⟩⟩,l,r⟩

theorem realize (fa : Fold.family a) (fb : Fold.family b) (h : 40≤n) (q : 40≤m) :
    ∃ x y, Fold.entry a 0 n x ∧ Fold.entry b 1 m y ∧
      ∀ A d, Fold.compatible A d x y ↔ A=10 ∧ 4≤d ∧ d≤Fold.last a b := by
  obtain ⟨u,ev⟩ := Fold.has fa (by decide : 0<2) h
  obtain ⟨v,od⟩ := Fold.has fb (by decide : 1<2) q
  refine ⟨u,v,ev,od,?_⟩
  obtain ⟨_,_,_,hu⟩ := ev
  obtain ⟨_,_,_,hv⟩ := od
  exact fun A d => center_law a b u v A d ⟨fa,hu.same⟩ ⟨fb,hv.same⟩

theorem moving (f : Fold.family a) (bit : r<2) (old : 40≤n) (lt : n<m)
    (h : Fold.entry a r n x) :
    ∃ z, Fold.entry a (1-r) m z ∧ ∀ d,
      (headAt a m<2^d ∧ Paired (headAt a m) d x z) ↔ m≤d ∧ d≤shared a r n :=
  Fold.across f bit old lt h

end UseBoth
