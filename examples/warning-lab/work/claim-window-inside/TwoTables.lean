import FewLeft
noncomputable section
namespace Window.Inside
open Window.K Window.Warning Finset

variable {n k d c j N p a b i y t h r m : ℕ}

theorem turn (hp : p.Prime) (ok : p≠2) (b : ℕ) :
    2^b ≡ 2^(b%(p-1)) [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have nv : (2 : ZMod p)≠0 := by
    have h : ¬p∣2 := by
      intro bad
      rcases (Nat.dvd_prime Nat.prime_two).mp bad with one|two
      · exact hp.ne_one one
      exact ok two
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp h
  rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  conv_lhs => rw [←Nat.mod_add_div b (p-1),pow_add,pow_mul,
    ZMod.pow_card_sub_one_eq_one nv,one_pow,mul_one]

theorem test (hp : p.Prime) (gt : 16<p)
    (h : ∀ i : Fin p, (along i.val 16).2 % p ≠ 2^(b%(p-1)) % p) (n : ℕ) :
    ways n 16 ≠ 2^b := by
  intro e
  have eq := (row_digit hp (Nat.mod_modEq n p) gt).trans
    (e ▸ turn hp (by omega) b : ways n 16 ≡ 2^(b%(p-1)) [MOD p])
  have no := h ⟨n%p,Nat.mod_lt _ hp.pos⟩
  rw [along_exact] at no
  exact no eq

theorem first_fails (n : ℕ) : ways n 16 ≠ 2^1218083957 :=
  test (p:=19) (by decide) (by decide) (by decide +kernel) n

theorem second_fails (n : ℕ) : ways n 16 ≠ 2^16771074169 :=
  test (p:=29) (by decide) (by decide) (by decide +kernel) n

theorem forced (hp : b.Prime) (big : 16775000≤b) (eq : ways n 16=2^b) :
    Split n 16 b 1 2 := by
  obtain ⟨c,s,e⟩ := reduction (m:=8) (by_itself hp)
    (by change Nat.lcmUpto 16+1<b;rw [constants.1];omega)
    (by change fee 16<b;rw [constants.2];omega) (by omega) eq
  have l : c∣720720 := constants.1 ▸ (show c ∣ Nat.lcmUpto 16 from s.left)
  have r : c+1∣1680 := constants.2 ▸ (show c+1 ∣ fee 16 from s.right)
  rcases short_list hp big l r e with rfl|⟨_,rfl⟩|⟨_,rfl⟩
  · exact s
  · exact (first_fails n eq).elim
  exact (second_fails n eq).elim

end Window.Inside
