import Family3Part2
import Base2
import Base3
import JustOne
noncomputable section
namespace Window.Cofactor
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

theorem clean2 (hp : p.Prime) (large : Long 2 p e)
    (eq : ways n 16=2^(2*p^e)) : 16<p ∧ p∉extra 2 := by
  by_contra bad
  have opts : p∈([2,3,5,7,11,13,17,23,29,31,41,43,73,89,127,307,5693,8191] : List ℕ) := by
    by_cases h : p≤16
    · have test : ∀ x : Fin 17, Nat.Prime x.val → x.val∈([2,3,5,7,11,13,17,23,29,31,41,43,73,89,127,307,5693,8191] : List ℕ) := by decide +kernel
      exact test ⟨p,by omega⟩ hp
    have mem : p∈extra 2 := by by_contra no;exact bad ⟨by omega,no⟩
    simp [extra] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    tauto
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have step := first_step (u:=6) (by decide) large (by decide)
    rw [←pow_succ'] at eq
    exact Window.Signs.cutoff2 n _ (by omega) eq
  · exact omit2_3 n e large eq
  · exact omit2_5 n e large eq
  · exact omit2_7 n e large eq
  · exact omit2_11 n e large eq
  · exact omit2_13 n e large eq
  · exact omit2_17 n e large eq
  · exact omit2_23 n e large eq
  · exact omit2_29 n e large eq
  · exact omit2_31 n e large eq
  · exact omit2_41 n e large eq
  · exact omit2_43 n e large eq
  · exact omit2_73 n e large eq
  · exact omit2_89 n e large eq
  · exact omit2_127 n e large eq
  · exact omit2_307 n e large eq
  · exact omit2_5693 n e large eq
  · exact omit2_8191 n e large eq

theorem clean3 (hp : p.Prime) (large : Long 3 p e)
    (eq : ways n 16=2^(3*p^e)) : 16<p ∧ p∉extra 3 := by
  by_contra bad
  have opts : p∈([2,3,5,7,11,13,17,23,31,89] : List ℕ) := by
    by_cases h : p≤16
    · have test : ∀ x : Fin 17, Nat.Prime x.val → x.val∈([2,3,5,7,11,13,17,23,31,89] : List ℕ) := by decide +kernel
      exact test ⟨p,by omega⟩ hp
    have mem : p∈extra 3 := by by_contra no;exact bad ⟨by omega,no⟩
    simp [extra] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    tauto
  simp only [List.mem_cons,List.not_mem_nil,or_false] at opts
  rcases opts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact omit3_2 n e large eq
  · have step := first_step (u:=3) (by decide) large (by decide)
    rw [←pow_succ'] at eq
    exact Window.Signs.cutoff3 n _ (by omega) eq
  · exact omit3_5 n e large eq
  · exact omit3_7 n e large eq
  · exact omit3_11 n e large eq
  · exact omit3_13 n e large eq
  · exact omit3_17 n e large eq
  · exact omit3_23 n e large eq
  · exact omit3_31 n e large eq
  · exact omit3_89 n e large eq

theorem regular (ha : a=2 ∨ a=3) (hp : p.Prime) (lo : 16<n) (late : n≠33)
    (eq : ways n 16=2^(a*p^e)) : 16<p ∧ Pair n 16 a p e a (a+1) := by
  have hit : Extra n 16 := (power_iff ..).mpr ⟨lo,_,eq⟩
  have big : Long a p e := Window.Inside.long_enough hit late eq
  have clear : 16<p ∧ p∉extra a := by
    rcases ha with rfl|rfl
    · exact clean2 hp big eq
    exact clean3 hp big eq
  obtain ⟨c,d,s⟩ := pair_of (m:=8) eq
  obtain ⟨rfl,rfl⟩ := (captured ha s hp clear.1 lo late eq).resolve_right clear.2
  exact ⟨clear.1,s⟩

end Window.Cofactor
