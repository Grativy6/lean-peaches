import OtherChildren

noncomputable section
namespace Stripes.Lifted
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling

variable {A a n b x y k l z e m q i j r u t C D W : ℕ} {β : ℤ}

open Stripes.Continue Deep

theorem first394 (even : k%2=0) :
    loss (cleared k) 394 9=if k%2048=462 ∨ k%2048=974 then 2 else 0 := by
  have trial : Live 462 10 4 3 7 2 3 :=
    ⟨ten.mpr (by decide),by decide,by decide,controls_ten.2.2.2⟩
  have site : Here 394 2 3 := Or.inl ⟨rfl,le_rfl,rfl⟩
  have left : symbol 1486 394 10=3 := third (c:=19) (h:=31)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  have right : symbol 1998 906 10=3 := third (c:=19) (h:=31)
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  obtain ⟨u,v,rule⟩ := (trial.band (early_budget (by decide))).rule
    (early_budget (by decide))
  have one := congrArg Prod.fst (rule.rule 1486 (by decide))
  have two := congrArg Prod.snd (rule.rule 1998 (by decide))
  change symbol 1486 394 10=(outcome u v 2).1 at one
  change symbol 1998 906 10=(outcome u v 3).2 at two
  rw [left] at one
  rw [right] at two
  have first : u=2 := by unfold outcome at one;split_ifs at one <;> simp at one;omega
  have second : v=3 := by unfold outcome at two;split_ifs at two <;> simp at two;omega
  subst u v
  have trueFor (i : ℕ) (small : i < 4) : i ∈ paid 2 3 ↔ i=0 ∨ i=1 := by
    interval_cases i <;> decide +kernel
  have h := local_rule site (by decide) trial rule (by omega : 462%2=k%2)
  rw [h]
  apply if_congr _ rfl rfl
  rw [trueFor (highBits k (widthAt 7 2)) (Nat.mod_lt _ (by decide))]
  norm_num [widthAt,highBits]
  omega

theorem even394 (even : k%2=0) :
    symbol k 394 11 ≤ 2 ∧
    loss (cleared k) 394 10 = if k%4096=1486 then 2 else 0 := by
  have site : Here 394 3 3 := Or.inl ⟨rfl,by decide,rfl⟩
  have live : Live 7630 10 4 3 7 3 3 :=
    ⟨ten.mpr (by decide),by decide,by decide,third (a:=394) (d:=10) (c:=19) (h:=31)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide)⟩
  have stop : symbol 7630 394 11=2 :=
    observed_index (e:=13) (b:=7630) (m:=1) (c:=21) (h:=33)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := separated_row site (by decide) live stop (by omega : 7630%2=k%2)
  refine ⟨h.1,?_⟩
  rw [h.2]
  apply if_congr _ rfl rfl
  norm_num [highBits,widthAt]
  omega

theorem odd394 (odd : k%2=1) :
    symbol k 394 10 ≤ 2 ∧
    loss (cleared k) 394 9 = if k%1024=443 then 2 else 0 := by
  have site : Here 394 2 3 := Or.inl ⟨rfl,by decide,rfl⟩
  have live : Live 955 10 4 3 7 2 3 :=
    ⟨ten.mpr (by decide),by decide,by decide,third (a:=394) (d:=9) (c:=16) (h:=26)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide)⟩
  have stop : symbol 955 394 10=2 :=
    observed_index (e:=13) (b:=955) (m:=1) (c:=18) (h:=30)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := separated_row site (by decide) live stop (by omega : 955%2=k%2)
  refine ⟨h.1,?_⟩
  rw [h.2]
  apply if_congr _ rfl rfl
  norm_num [highBits,widthAt]
  omega

theorem even650 (even : k%2=0) :
    symbol k 650 11 ≤ 2 ∧
    loss (cleared k) 650 10 = if k%4096=2638 then 2 else 0 := by
  have site : Here 650 3 5 := Or.inr ⟨rfl,by decide,rfl⟩
  have live : Live 590 10 4 3 7 3 5 :=
    ⟨ten.mpr (by decide),by decide,by decide,right_observations.1⟩
  have stop : symbol 590 650 11=2 :=
    observed_index (e:=13) (b:=590) (m:=1) (c:=21) (h:=33)
      (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
  have h := separated_row site (by decide) live stop (by omega : 590%2=k%2)
  refine ⟨h.1,?_⟩
  rw [h.2]
  apply if_congr _ rfl rfl
  norm_num [highBits,widthAt]
  omega

theorem odd650 (odd : k%2=1) : symbol k 650 10 ≤ 2 := by
  by_contra! high
  have top : 3 ≤ symbol k 138 9 := by
    by_contra! miss
    have no := mt (seeds138 k 9).mp (by omega)
    have hi := (last_two le_rfl (by decide : 138 < 2^9)
      (by decide) (by omega) no).2.1
    change symbol k 650 10 ≤ 2 at hi
    omega
  have current := from_ten (m:=2) (by decide) top
  have old := odd_stop.1
  have reach := early_budget (by decide : 3 ≤ 7)
  obtain ⟨u,v,r,eq⟩ := old.classify reach
  have same := eq.mp ((by_index old reach).2 odd_stop.2)
  have word := live_equal current old (early_budget (by decide))
    (equal_base current old (by omega))
  have step := congrArg Prod.snd (r.rule k word)
  change symbol k 650 10=(outcome u v _).2 at step
  rw [outcome,ite_eq_left same] at step
  split at step <;> simp at step <;> omega

end Stripes.Lifted
