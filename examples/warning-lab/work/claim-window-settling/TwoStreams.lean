import Mirror

namespace Window.Settling
open Finset Window.K Window.Cover Window.Census

def Same (x y : ℕ → ℕ) : Prop := ∀ b, x b ≡ y b [MOD 2^b]

theorem same_iff {u v : D} {x y : ℕ → ℕ} (a : Reports u x) (b : Reports v y) :
    Same x y ↔ u=v := by
  rw [←PadicInt.ext_of_toZModPow]
  apply forall_congr'
  intro n
  rw [←ZMod.natCast_eq_natCast_iff,a n |>.symm,b n |>.symm]

theorem at_most (k : ℕ) (hk : 0<k) (s : Finset (ℕ → ℕ))
    (all : ∀ y ∈ s, Stream y ∧ ¬Fixed k y)
    (separate : ∀ x ∈ s, ∀ y ∈ s, Same x y → x=y) : s.card ≤ k-1 := by
  classical
  have reps (y : ℕ → ℕ) : ∃ z : D, y ∈ s → Reports z y := by
    by_cases h : y ∈ s
    · obtain ⟨z,r,_⟩ := realize (all y h).1
      exact ⟨z,fun _ => r⟩
    · exact ⟨0,fun e => (h e).elim⟩
  choose f hf using reps
  have inj : Set.InjOn f s :=
    fun x hx y hy eq => separate x hx y hy ((same_iff (hf x hx) (hf y hy)).mpr eq)
  rw [←card_image_of_injOn inj]
  apply exceptional_count _ hk
  intro z hz
  obtain ⟨y,h,rfl⟩ := mem_image.mp hz
  exact (exceptional_iff hk (hf y h)).mpr (all y h).2

theorem two_only (x : ℕ → ℕ) (s : Stream x) :
    ¬Fixed 3 x ↔ Same x signal ∨ Same x mirror := by
  classical
  obtain ⟨a,ha,_⟩ := realize coherent
  obtain ⟨b,hb,_⟩ := realize mirror_stream
  obtain ⟨z,hz,_⟩ := realize s
  have ne : a ≠ b := by
    intro e
    have bad := (same_iff ha hb).mpr e 2
    rw [separation.1,separation.2] at bad
    exact (by decide : ¬2 ≡ 0 [MOD 2^2]) bad
  have u := (exceptional_iff (k:=3) (by decide) ha).mpr never
  have v := (exceptional_iff (k:=3) (by decide) hb).mpr mirror_never
  rw [←exceptional_iff (by decide) hz,same_iff hz ha,same_iff hz hb]
  constructor
  · intro w
    by_contra! more
    have lim := exceptional_count 3 (by decide) {z,a,b} (by
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl <;> assumption)
    rw [card_insert_of_notMem (by simp [more.1,more.2]),
        card_insert_of_notMem (by simp [ne]),card_singleton] at lim
    omega
  · rintro (rfl|rfl) <;> assumption

theorem three_price (x : ℕ → ℕ) (s : Stream x) (bad : ¬Fixed 3 x)
    (b bits : ℕ) (pos : 0<b) : Given 3 b (x b) bits ↔ (b+1)/2+1 ≤ bits := by
  have e : (rows 3 b (x b)).card = line 3 b := by
    rcases (two_only x s).mp bad with h|h
    · rw [show rows 3 b (x b) = rows 3 b (signal b) by
          unfold rows; rw [show x b%2^b=signal b%2^b from h b],reaches_line _ pos]
    · rw [show rows 3 b (x b) = rows 3 b (mirror b) by
          unfold rows; rw [show x b%2^b=mirror b%2^b from h b],mirror_line _ pos]
  rw [private_iff _ _ _ _ (by decide) pos,width_iff,now_exact,e,line,
    show 2^zeros ((3:ℕ).log2+1) 3=1 by decide]
  exact Nat.pow_lt_pow_iff_right (by decide : 1<2)

theorem no_constant (y : ℕ) :
    ¬Same signal (fun _ => y) ∧ ¬Same mirror (fun _ => y) := by
  have h := (two_only (fun _ => y) (fun _ _ _ => Nat.ModEq.refl _)).not.mp
    (not_not.mpr (prime_constant 3 y (by decide)))
  exact ⟨fun a => h (.inl (fun b => (a b).symm)),fun a => h (.inr (fun b => (a b).symm))⟩

end Window.Settling
