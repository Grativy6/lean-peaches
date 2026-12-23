import TwoHits

noncomputable section
namespace Window.FiniteHits
open Polynomial Window.K Window.Warning Window.Settling

theorem no_accumulation {k : ℕ} (hk : 3≤k) (z : D) (h : Accumulates k z) : False := by
  have pk : 0<k := by omega
  obtain ⟨q,step⟩ := neighbours h pk
  obtain ⟨mon,deg⟩ := cleared_degree k
  obtain ⟨H,make⟩ := auxiliary (cleared k) k mon deg pk
  let C := q+Difference.cost k
  let U := 29*C+3*(16*k+1)+H+1
  obtain ⟨x,xlo,hx,cx⟩ := arbitrarily_close h q (2^U)
  have px : 0<x := (Nat.two_pow_pos _).trans_le xlo
  have big : U ≤ x.log2 := (Nat.le_log2 px.ne').mpr xlo
  have pu : 0<x.log2 := by unfold U at big;omega
  have enough : C ≤ k*x.log2 :=
    le_trans (by unfold U at big;omega : C ≤ x.log2) (Nat.le_mul_of_pos_left _ pk)
  let a := k*x.log2-C
  have paid : a+C=k*x.log2 := Nat.sub_add_cancel enough
  let V := (32+k+1)*(32*x.log2)
  obtain ⟨y,ylo,hy,cy⟩ := arbitrarily_close h q (max x (2^V))
  have xy : x≤y := le_trans (le_max_left _ _) ylo
  have v : V≤y.log2 := (Nat.le_log2 (px.trans_le xy).ne').mpr ((le_max_right _ _).trans ylo)
  have dv := step x y a xy hx hy cx cy paid.le
  obtain ⟨t,ge,large,lo,up⟩ := choose_scale k x.log2 y.log2 pu v
  obtain ⟨A,B,sa,sb,ne,diag⟩ := make t (by omega)
  exact incompatible h hk hx hy big (Nat.le_add_left _ _) paid dv (by omega)
    large lo up sa sb ne diag

theorem endless_iff (k : ℕ) : Endless k ↔ k≤1 := by
  constructor
  · intro h
    by_contra! hk
    by_cases two : k=2
    · subst k
      obtain ⟨n,ge,hit⟩ := h 91
      have := (two_iff _).mp hit
      omega
    obtain ⟨z,hz⟩ := point h
    exact no_accumulation (by omega) z hz
  · intro small M
    interval_cases k
    · exact ⟨M+1,by omega,(zero_iff _).mpr (by omega)⟩
    · have le := Nat.lt_two_pow_self (n:=M+2)
      exact ⟨2^(M+2)-1,by omega,(one_iff _).mpr ⟨M+2,by omega,by omega⟩⟩

theorem cutoff_iff (k : ℕ) : (∃ M : ℕ, ∀ n ≥ M, ¬ Extra n k) ↔ 2≤k := by
  have e := not_congr (endless_iff k)
  unfold Endless at e
  push Not at e
  exact e

theorem finite_iff (k : ℕ) : Set.Finite {n : ℕ | Extra n k} ↔ 2≤k := by
  rw [←cutoff_iff]
  constructor
  · intro fin
    obtain ⟨m,u⟩ := fin.bddAbove
    exact ⟨m+1,fun n ge hit => (Nat.not_le_of_lt ge) (u (show n ∈ {i | Extra i k} from hit))⟩
  · rintro ⟨M,no⟩
    apply (Set.finite_Iio M).subset
    intro n he
    exact lt_of_not_ge fun ge => no n ge he

theorem last_iff (k : ℕ) :
    (∃ N : ℕ, Extra N k ∧ ∀ n : ℕ, Extra n k → n≤N) ↔ 2≤k := by
  constructor
  · rintro ⟨N,_,last⟩
    exact (cutoff_iff _).mp ⟨N+1,fun n ge hit => (Nat.not_le_of_lt ge) (last n hit)⟩
  · intro hk
    obtain ⟨N,hN,last⟩ := ((finite_iff _).mpr hk).exists_maximalFor id _
      ⟨2*k+1,halfway _⟩
    exact ⟨N,hN,fun n hit => le_of_not_gt fun gt => gt.not_ge (last hit gt.le)⟩

end Window.FiniteHits
