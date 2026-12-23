import TwentyNine

namespace Window.Growing
open Window.K Window.Warning Window.Meters

variable {k m b n L d : ℕ}

theorem room_width (hk : 0<k) (hm : Odd m) (space : Room k m b L d)
    (count : 2^b ≤ ways n k) :
    (2^L+1)*(stepSize k m d*k) < n+1 := by
  let s := stepSize k m d
  have ps : 0<s := step_positive hm
  have x := (Nat.pow_le_pow_left
    (fit (r:=s-1) (by change s-1<s;omega : s-1 < stepSize k m d) L) k)
  rw [←pow_mul,Nat.mul_comm (L+d+charge k m) k] at x
  have bound := (x.trans (Nat.pow_le_pow_right (by decide) space)).trans
    (count.trans (upper n k))
  have le := (Nat.pow_le_pow_iff_left hk.ne').mp bound
  change (2^L+1)*(stepSize k m d*k) < n+1
  omega

theorem next_exact (hk : 0<k) (hm : Odd m) (le : L≤b)
    (start : (2^L+1)*(stepSize k m d*k) < n+1)
    (beyond : k<n) (hit : ways n k=2^b) :
    let y := n+stepSize k m d
    n<y ∧ y ≡ n [MOD 2^d*m] ∧ y ≡ n [MOD 2^(k.log2+d)] ∧
      Echo k (2^d*m) L y b := by
  intro y
  have ss : 0<stepSize k m d := step_positive hm
  have lt : n<y := by unfold y;omega
  have jump : y ≡ n [MOD stepSize k m d] := Nat.add_mod_right _ _
  have whole : 2^d*m ∣ stepSize k m d := by
    apply Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (Nat.le_add_left _ _))
    unfold cycle
    split
    · exact dvd_refl _
    · exact dvd_mul_left _ _
  have first := jump.of_dvd whole
  have second := jump.of_dvd (dvd_mul_right _ (cycle k m))
  have above : 2^b<ways y k := by
    rw [←hit]
    exact (grows n k hk).trans_le (ways_mono_runs _ _ _ lt)
  have close := within_step hk start hit.le above
  obtain ⟨l,a⟩ := high_digits le above close
  have align := both_repeat hm jump
  rw [hit] at align
  refine ⟨lt,first,second,beyond.trans lt,le,above,l,a,align,?_⟩
  intro fake
  obtain ⟨_,v,e⟩ := (power_iff _ _).mp fake
  rw [e,Nat.log2_two_pow] at l
  exact above.ne (by rw [e,l])

theorem next_echo (hk : 0<k) (hm : Odd m) (space : Room k m b L d)
    (beyond : k<n) (hit : ways n k=2^b) :
    let y := n+stepSize k m d
    n<y ∧ y ≡ n [MOD 2^d*m] ∧ y ≡ n [MOD 2^(k.log2+d)] ∧
      Echo k (2^d*m) L y b :=
  next_exact hk hm (by have := (lengths hk space).trans (Nat.div_le_self b k);omega)
    (room_width hk hm space hit.ge) beyond hit

theorem one_step_control :
    stepSize 1 (7*31) 6=13888 ∧ Echo 1 (2^6*(7*31)) 8 4208191 22 := by
  have q := next_exact (by decide : 0<1) (by decide : Odd (7*31))
    (by decide : 8≤22)
    (by decide +kernel : (2^8+1)*(stepSize 1 (7*31) 6*1)<4194303+1) (by decide : 1<4194303)
    (by rw [one_count];decide)
  have a := q.2.2.2
  have h : stepSize 1 (7*31) 6=13888 := by decide +kernel
  rw [h] at a
  exact ⟨h,a⟩

end Window.Growing
