import PriceKit

/- Room A. Increase the public precision or the restart precision
   separately. The two changes have opposite effects. -/
noncomputable section
namespace TwoWidths
open Window.K Window.Warning Window.Warning.Lift Window.Binary Window.Cover Window.Census
open PriceKit Finset
open scoped Classical
set_option maxHeartbeats 2000000

theorem doubled (k b : ℕ) : span k (b+1)=span k b+span k b := by
  unfold span
  rw [← Nat.add_assoc,pow_succ,mul_two]

theorem more (k b y : ℕ) (p : 0<k) :
    possible k b (b+1) y = (range (span k (b+1))).filter (Slice k b y) := by
  ext r
  rw [possible,PriceKit.mem (show 0<span k (b+1) from Nat.two_pow_pos _),mem_filter,mem_range]
  constructor
  · rintro ⟨n,h,rfl⟩
    refine ⟨Nat.mod_lt _ (Nat.two_pow_pos _),stable_slice _ _ _ p _ h _ ?_⟩
    exact (Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow 2
      (show k.log2+b ≤ k.log2+(b+1) by omega))).symm
  · rintro ⟨l,h⟩
    exact ⟨r,h,Nat.mod_eq_of_lt l⟩

theorem more_card (k b y : ℕ) (p : 0<k) :
    (possible k b (b+1) y).card = 2*(Window.Cover.rows k b y).card := by
  have e : Window.Cover.rows k b y = (range (span k b)).filter (Slice k b y) := by
    ext n
    rw [mem_rows,mem_filter,mem_range]
    rfl
  rw [more _ _ _ p,doubled,e,card_filter,card_filter,sum_range_add,two_mul]
  congr 1
  apply sum_congr rfl
  intro n _
  have h : Slice k b y (span k b+n) ↔ Slice k b y n := by
    have f := period_upper _ _ b (top k p).2 n (Nat.zero_le _)
    unfold Slice Nat.ModEq
    rw [Nat.add_comm,span,f]
  exact if_congr h rfl rfl

theorem previous (k b y : ℕ) (p : 0<k) :
    possible k (b+1) b y = (range (span k b)).filter
      (fun n => Slice k (b+1) y n ∨ Slice k (b+1) y (span k b+n)) := by
  let q := span k b
  have qpos : 0<q := Nat.two_pow_pos _
  ext r
  rw [possible,PriceKit.mem qpos,mem_filter,mem_range]
  constructor
  · rintro ⟨n,h,rfl⟩
    have copy : Slice k (b+1) y (n%span k (b+1)) :=
      stable_slice _ _ _ p _ h _ (Nat.mod_mod _ _).symm
    rw [doubled] at copy
    let w := n%(q+q)
    have lw : w<q+q := Nat.mod_lt _ (by omega)
    have e : w%q = n%q := Nat.mod_mod_of_dvd n (show q∣q+q from dvd_add (dvd_refl _) (dvd_refl _))
    change Slice _ _ _ w at copy
    refine ⟨Nat.mod_lt _ qpos,?_⟩
    change Slice _ _ _ (n%q) ∨ Slice _ _ _ (q+n%q)
    rw [←e]
    by_cases lo : w<q
    · rw [Nat.mod_eq_of_lt lo]
      exact Or.inl copy
    · rw [Nat.mod_eq_sub_mod (show q≤w by omega),Nat.mod_eq_of_lt (by omega : w-q<q),
        Nat.add_sub_of_le (by omega : q≤w)]
      exact Or.inr copy
  · rintro ⟨l,h|h⟩
    · exact ⟨r,h,Nat.mod_eq_of_lt l⟩
    · exact ⟨span k b+r,h,by rw [Nat.add_mod_left,Nat.mod_eq_of_lt l]⟩

theorem previous_card (k b y : ℕ) (p : 0<k) :
    (possible k (b+1) b y).card = mixed k b y + locked k b y := by
  rw [previous _ _ _ p,mixed,locked,Window.Cover.rows,filter_filter,card_filter,card_filter,
      card_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro n _
  have h := account_one k b y n
  unfold yes at h
  simp only [span,Slice,Nat.ModEq,eq_comm (a:=y%2^(b+1))]
  split_ifs at h ⊢ <;> omega

end TwoWidths

namespace TwoWidths
open PriceKit Window.Census

theorem six_counts :
    (possible 14 11 11 0).card=124 ∧ (possible 14 11 12 0).card=248 ∧
    (possible 14 12 11 0).card=31 ∧ (possible 14 12 12 0).card=60 ∧
    (possible 14 12 11 2048).card=95 ∧ (possible 14 12 12 2048).card=188 := by
  have p : 0<14 := by decide
  obtain ⟨s,l,r⟩ := allocation
  have m : mixed 14 11 2048 = 2 :=
    (mixed_formula _ _ _ p (by decide)).trans ((mixed_formula _ _ _ p (by decide)).symm.trans s)
  rw [diagonal _ _ _ p,more_card 14 11 0 p,previous_card 14 11 0 p,
    diagonal _ _ _ p,previous_card 14 11 2048 p,diagonal _ _ _ p,before,after_zero,after_one,
    s,m,l,r]
  decide

theorem six_costs (c : ℕ) :
    (cost 14 11 11 0 c ↔ 7≤c) ∧ (cost 14 11 12 0 c ↔ 8≤c) ∧
    (cost 14 12 11 0 c ↔ 5≤c) ∧ (cost 14 12 12 0 c ↔ 6≤c) ∧
    (cost 14 12 11 2048 c ↔ 7≤c) ∧ (cost 14 12 12 2048 c ↔ 8≤c) := by
  obtain ⟨a,b,d,e,f,g⟩ := six_counts
  have p : 0<14 := by decide
  have exact11 (x y : ℕ) := cost_iff 14 x 10 y c p
  have exact12 (x y : ℕ) := cost_iff 14 x 11 y c p
  norm_num only [Nat.reduceAdd] at exact11 exact12
  rw [exact11,exact12,exact11,exact12,exact11,exact12,a,b,d,e,f,g]
  simp only [←Window.K.width_iff]
  rw [show Window.K.width 124=7 by decide,show Window.K.width 248=8 by decide,
    show Window.K.width 31=5 by decide,show Window.K.width 60=6 by decide,
    show Window.K.width 95=7 by decide,show Window.K.width 188=8 by decide]
  simp

end TwoWidths
