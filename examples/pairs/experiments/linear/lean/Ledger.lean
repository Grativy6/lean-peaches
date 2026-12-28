import Decode

namespace Roster
open ClosingTime CherryPicker

def save (d n : Nat) (x : Book) (z : Batch) := code d n x.length (failures z)
def read (d n : Nat) (y : Book) (r : Report) (c : Nat) :=
  decode d n y.length (losses r) (gaps r) c
variable {d n m : Nat} {x a y : Book} {z b : Batch} {r : Report}

theorem bounded (hn : 0<n) (x : Book) (z : Batch) : save d n x z<price d n :=
  fits (by omega) (Nat.min_le_right _ _) _ _

theorem recover (ok : allowed d n x z y r) :
    read d n y r (save d n x z)=some (lost x y,failures z-losses r) := by
  obtain ⟨s,t,c⟩ := ok
  have g := totals t.truthful
  have h := t.nonempty
  have eq := t.size
  have len := s.2.1.length_le
  have shownLe : losses r≤shown r := by unfold shown;omega
  apply reader.mpr
  unfold lost save
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  rw [show y.length+(x.length-y.length)=x.length by omega,
      show losses r+(failures z-losses r)=failures z by omega]

theorem answers (ok : allowed d n x z y r) {j k : Nat}
    (result : read d n y r (save d n x z)=some (j,k)) :
    (j=0 ↔ x=y) ∧ (0<k ↔ Hidden z r) ∧
    (losses r*n<(losses r+k)*shown r ↔ Inflated z r) := by
  rw [recover ok] at result
  cases result
  obtain ⟨s,t,_⟩ := ok
  obtain ⟨_,h,_⟩ := totals t.truthful
  refine ⟨zero_iff s,by unfold Hidden;omega,?_⟩
  rw [Nat.add_sub_of_le h,by_failures t.truthful,t.size]

theorem sameCounts (left : allowed d n x z y r) (right : allowed d n a b y r)
    (same : save d n x z=save d n a b) : x.length=a.length ∧ failures z=failures b := by
  have eq := recover left
  rw [same,recover right,Option.some.injEq,Prod.mk.injEq] at eq
  have p := left.1.2.1.length_le
  have q := right.1.2.1.length_le
  have l := (totals left.2.1.truthful).2.1
  have h := (totals right.2.1.truthful).2.1
  unfold lost at eq;omega

theorem enough (hn : 0<n) (cap : price d n≤m) : works d n m := by
  refine ⟨fun x z => ⟨save d n x z,Nat.lt_of_lt_of_le (bounded hn x z) cap⟩,?_⟩
  intro x z a b y r left right same
  have u := recover left
  have e : save d n x z=save d n a b := congrArg Fin.val same
  have p := answers left u
  rw [e] at u
  have q := answers right u
  exact ⟨p.1.symm.trans q.1,p.2.1.symm.trans q.2.1,p.2.2.symm.trans q.2.2⟩

theorem minimum (d n m : Nat) (hn : 0<n) : works d n m ↔ price d n≤m :=
  ⟨fun ok => lower (forgetRate ok),enough hn⟩
theorem noExtra (d n m : Nat) (hn : 0<n) : basic d n m ↔ works d n m :=
  ⟨fun ok => enough hn (lower ok),forgetRate⟩

end Roster
