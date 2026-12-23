import HighBit
namespace Window.Menu
open Window.K Window.Warning

variable {m k b d : ℕ}

/-- An observer who can also tell if a matching count fits in the visible digits. -/
theorem checked (hi : 2^b<m^d) :
    Realizes k b ↔ ∃ n>k, ways n k ≡ 2^b [MOD m^d] ∧ carries m k d n=false := by
  constructor
  · rintro ⟨n,l,e⟩
    have h : ways n k ≡ 2^b [MOD m^d] := by rw [e]
    exact ⟨n,l,h,(enough hi h).mp e⟩
  · rintro ⟨n,l,h,c⟩
    exact ⟨n,l,(enough hi h).mpr c⟩

/-- Every spurious target eventually forces all of its matching rows above
    each fixed bound. No monotonicity of the chosen rows is assumed. -/
theorem escape (hm : 1<m) :
    ¬Realizes k b ↔
    ∀ N, ∃ D, ∀ d≥D, ∀ n>k, ways n k ≡ 2^b [MOD m^d] → N<n := by
  constructor
  · intro bad N
    let h := max (ways N k) (2^b)
    refine ⟨(Nat.log m h).succ,?_⟩
    intro d le n gt eq
    by_contra! small
    have big := (Nat.lt_pow_succ_log_self hm h).trans_le (Nat.pow_le_pow_right (by omega) le)
    have up := (ways_mono_runs k _ _ small).trans (le_max_left (ways N k) (2^b))
    exact bad ⟨n,gt,eq.eq_of_lt_of_lt (up.trans_lt big) ((le_max_right _ _).trans_lt big)⟩
  · rintro goes ⟨n,l,e⟩
    obtain ⟨d,t⟩ := goes n
    exact Nat.lt_irrefl n (t d le_rfl n l (by rw [e]))

theorem returns_bounded (hm : 1<m) :
    Realizes k b ↔ ∃ N, ∀ D, ∃ d≥D, ∃ n>k, n≤N ∧ ways n k ≡ 2^b [MOD m^d] := by
  refine ⟨fun ⟨n,hi,eq⟩ => ⟨n,fun D => ⟨D,le_rfl,n,hi,le_rfl,by rw [eq]⟩⟩,?_⟩
  rintro ⟨N,f⟩
  by_contra h
  obtain ⟨D,e⟩ := (escape hm).mp h N
  obtain ⟨d,l,n,hi,small,t⟩ := f D
  exact small.not_gt (e d l n hi t)

theorem predicts_all (high : 2^b<m^d) (bad : ¬Realizes k b) :
    ∀ n>k, ways n k ≡ 2^b [MOD m^d] → m^d+2^b≤ways n k := by
  intro n l e
  rw [Nat.ModEq,Nat.mod_eq_of_lt high] at e
  have z : 0 < ways n k/m^d := by
    by_contra! zero
    have eq := Nat.mod_add_div (ways n k) (m^d)
    rw [e,Nat.eq_zero_of_le_zero zero,mul_zero,add_zero] at eq
    exact bad ⟨n,l,eq.symm⟩
  have h := Nat.mod_add_div (ways n k) (m^d)
  rw [e] at h
  have := Nat.le_mul_of_pos_right (m^d) z
  omega

end Window.Menu
