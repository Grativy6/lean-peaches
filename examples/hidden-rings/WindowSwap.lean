import Watch
import BalanceCell

/- A transfer made *before* the first recording can preserve an
   entire movie. The positions are chosen using repetition, and the
   subsequent counting argument uses only the recorded information. -/
noncomputable section
namespace WindowSwap
open WindowPeriod Watch GapWord SwapBits Finset
variable {n k m i j s : ℕ} {p : Word} {e : Bool}

theorem drop_bit (l : m≤i) (p : Word) : bit (p.drop m) (i-m)=bit p i := by
  rw [bit,bit,List.getElem?_drop,Nat.add_sub_of_le l]

theorem preserve (cut : m≤s) (a : p[s]?=some true) (l : s<i) (r : s<j)
    (t : i<p.length) (u : j<p.length) (diff : bit p i≠bit p j) :
    tag m (exchange p i j)=tag m p := by
  have di : i-m<(p.drop m).length := by rw [List.length_drop];omega
  have dj : j-m<(p.drop m).length := by rw [List.length_drop];omega
  have hit : (p.drop m)[s-m]?=some true := by
    rw [List.getElem?_drop,Nat.add_sub_of_le cut,a]
  have opposite : bit (p.drop m) (i-m)≠bit (p.drop m) (j-m) := by
    rwa [drop_bit (by omega : m≤i),drop_bit (by omega : m≤j)]
  have b : (exchange p i j).drop m = exchange (p.drop m) (i-m) (j-m) := by
    rw [exchange,exchange,List.drop_set,ite_eq_right (by omega : ¬j<m),
        List.drop_set,ite_eq_right (by omega : ¬i<m),drop_bit (by omega : m≤i),
        drop_bit (by omega : m≤j)]
  rw [tag,tag,b,clocks,clocks,keep_count di dj opposite,
    keep_last hit (by omega : s-m<i-m) (by omega : s-m<j-m)]
  rw [exchange,List.take_set_of_le (by omega : m≤j),List.take_set_of_le (by omega : m≤i)]

theorem find (l : k≤n) (g : late (n+2) k) (len : p.length=n)
    (bad : Partners.repeated n e p) :
    ∃ q, q.length=n ∧ tag (n-k) q=tag (n-k) p ∧ near n e p q := by
  obtain ⟨u,v,a,b,on,d⟩ := WindowPeriod.partner g (by omega) bad
  have first : 2≤u.val := by omega
  have r : 2≤(lastPos n).val := by simp only [lastPos];omega
  have y : 2≤v.val := by omega
  have ne : v ≠ lastPos n := fun h => d (congrArg (wrap n e p) h)
  have z : v.val ≠ n+1 := fun h => ne (Fin.ext h)
  have lt : u.val-2 < v.val-2 := by omega
  have m : u.val-2 < (lastPos n).val-2 := by simp only [lastPos];omega
  have t : (lastPos n).val-2<p.length := by simp only [lastPos];omega
  have j : v.val-2<p.length := by omega
  have hit : p[u.val-2]?=some true := by
    rw [value e p first,get (by omega)] at on
    rw [List.getElem?_eq_getElem (by omega),on]
  have diff : bit p (v.val-2) ≠ bit p ((lastPos n).val-2) := by
    rw [← value e p y,← value e p r]
    exact d
  refine ⟨exchange p (v.val-2) ((lastPos n).val-2),?_,
    preserve (by omega) hit lt m j t diff,?_,v,?_⟩
  · rwa [size]
  · rw [value e _ r,value e _ r,changed t]
    exact diff.symm
  intro w e₁ e₂
  by_cases h : w.val<2
  · exact front e p _ w h
  have x : w.val≠v.val := fun h => e₁ (Fin.ext h)
  have xx : w.val ≠ (lastPos n).val := fun h => e₂ (Fin.ext h)
  rw [value e _ (by omega),value e _ (by omega),fixed (by omega) (by omega)]

def red (n k : ℕ) (d : Tag) (e : Bool) : Finset Word := by
  classical
  exact (block n k d).filter (Partners.repeated n e)

theorem marked {d : Tag} :
    p∈red n k d e ↔ p∈block n k d ∧ Partners.repeated n e p := by
  classical
  simp [red]

theorem half (l : k≤n) (g : late (n+2) k) (odd : (n+2)%2=1)
    (d : Tag) (e : Bool) : 2*(red n k d e).card≤(block n k d).card := by
  classical
  let A := block n k d
  let B := red n k d e
  have sub : B ⊆ A := fun _ t => (marked.mp t).1
  have obtain_one : ∀ p ∈ B, ∃ q ∈ A \ B, near n e p q := by
    intro p b
    obtain ⟨v,m⟩ := marked.mp b
    obtain ⟨len,a⟩ := inside.mp v
    obtain ⟨q,t,w,u⟩ := find l g len m
    have f : q∈A := inside.mpr ⟨t,w.trans a⟩
    exact ⟨q,mem_sdiff.mpr ⟨f,fun h => Partners.safe odd m u (marked.mp h).2⟩,u⟩
  let choose : Word → Word := fun p =>
    if m : p∈B then Classical.choose (obtain_one p m) else []
  have ok : ∀ p ∈ B, choose p ∈ A \ B ∧ near n e p (choose p) := by
    intro p m
    simp only [choose,dite_eq_left m]
    exact Classical.choose_spec (obtain_one p m)
  have b : B.card ≤ (A \ B).card := by
    apply card_le_card_of_injOn choose (fun p m => (ok p m).1)
    intro p m q t eq
    have u := (ok p m).2
    have v := (ok q t).2
    rw [eq] at u
    exact Partners.unique odd (inside.mp (sub m)).1 (inside.mp (sub t)).1
      (marked.mp m).2 (marked.mp t).2 u v
  have a := card_sdiff_add_card_eq_card sub
  change 2*B.card≤A.card
  omega

end WindowSwap
