import MovingWindow

namespace Window.Growing
open Window.K Window.Warning Window.Meters

variable {k m M n d L b : ℕ}

-- Count all high places after the leading digit.
theorem inside (lo : L≤b) (h : 2^b<n) :
    n/2^(b-L)=2^L ↔ n-2^b<2^(b-L) := by
  have e : 2^L*2^(b-L)=2^b := by rw [←pow_add,Nat.add_sub_of_le lo]
  constructor
  · intro t
    have u : n/2^(b-L)<2^L+1 := by omega
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),Nat.add_mul,one_mul,e] at u
    omega
  · intro t
    exact Nat.div_eq_of_lt_le (e.trans_le h.le) (by rw [Nat.add_mul,one_mul,e];omega)

theorem location (hi : 2^b<n) (near : n-2^b<2^(b-L)) :
    n.log2=b := by
  have t := Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le b L)
  rw [Nat.log2_eq_iff (by omega : n≠0),pow_succ]
  exact ⟨hi.le,by omega⟩

theorem tower (e : Echo k M L n b) :
    ∃ j, 0<j ∧ ways n k=2^b+M*j ∧ M*j<2^(b-L) := by
  obtain ⟨_,lo,hi,_,top,modu,_⟩ := e
  obtain ⟨j,t⟩ := (Nat.modEq_iff_dvd' hi.le).mp modu.symm
  have low := (inside lo hi).mp top
  exact ⟨j,by by_contra! h;rw [show j=0 by omega,mul_zero] at t;omega,by omega,by omega⟩

theorem fixed_ceiling (e : Echo k M L n b) : M<2^(b-L) := by
  obtain ⟨j,pos,_,lt⟩ := tower e
  exact (Nat.le_mul_of_pos_right M pos).trans_lt lt

theorem one_count_iff (lo : L≤b) (hn : 1<n) :
    Echo 1 M L n b ↔ ∃ j, 0<j ∧ n+1=2^b+M*j ∧ 0<M*j ∧ M*j<2^(b-L) := by
  constructor
  · intro e
    have hi := e.2.2.1
    obtain ⟨j,p,u,q⟩ := tower e
    rw [one_count] at u hi
    exact ⟨j,p,u,by omega,q⟩
  · rintro ⟨j,_,h,p,u⟩
    have a : 2^b<ways n 1 := by rw [one_count];omega
    have t : ways n 1-2^b<2^(b-L) := by rw [one_count];omega
    have index := location a t
    refine ⟨hn,lo,a,index,(inside lo a).mpr t,?_,?_⟩
    · rw [one_count,h]
      exact Nat.add_mul_mod_self_left _ _ _
    · intro hit
      obtain ⟨_,i,e⟩ := (power_iff _ _).mp hit
      rw [e,Nat.log2_two_pow] at index
      exact a.ne (by rw [e,index])

theorem exact_one (hp : 0<M) :
    (∃ n, Echo 1 M L n b) ↔ M<2^(b-L) := by
  refine ⟨fun ⟨_,e⟩ => fixed_ceiling e,?_⟩
  intro h
  have lo : L≤b := by
    by_contra! high
    rw [Nat.sub_eq_zero_of_le high.le,pow_zero] at h
    omega
  have p := h.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le b L))
  exact ⟨2^b+M-1,(one_count_iff lo (by omega)).mpr
    ⟨1,by decide,by rw [mul_one];omega,by simpa using hp,by simpa using h⟩⟩

theorem combined_limit (hm : 0<m) :
    2^d*m<2^(b-L) ↔ L+d+m.log2<b := by
  have low := Nat.log2_self_le hm.ne'
  have high := Nat.lt_log2_self (n:=m)
  constructor
  · intro h
    have a := (Nat.mul_le_mul_left (2^d) low).trans_lt h
    rw [←pow_add] at a
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp a
    omega
  · intro h
    have a := Nat.mul_lt_mul_of_pos_left high (Nat.two_pow_pos d)
    rw [←pow_add] at a
    exact a.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem sharp_split (hm : 0<m) :
    (∃ n, Echo 1 (2^d*m) L n b) ↔ L+d+m.log2<b :=
  (exact_one (Nat.mul_pos (Nat.two_pow_pos d) hm)).trans (combined_limit hm)

end Window.Growing
