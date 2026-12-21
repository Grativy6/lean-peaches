import Chase

/- One immutable reader. The controller can choose the entire plan
   in advance. The choice must respect the reader's fixed labeling. -/
namespace Fixed
open Capacity Blocks Shared Chase

variable {k n N : Nat}

theorem longer {tag : Nat → Fin k} {m} (h : serves tag n m) (l : m≤N) :
    serves tag n N := by
  intro s p
  obtain ⟨B,r,a,u⟩ := h s p
  exact ⟨B,r,a,fun t v i => Nat.lt_of_lt_of_le (u t v i) l⟩

theorem last_block (pos : 0<k) {B : Layout k n} {base}
    (floor : ∀ a, base ≤ B.site n a) (limit : ∀ a, B.site n a < N) :
    base+k ≤ N := by
  have z := limit ⟨0,pos⟩
  have e := span _ (B.unique n (Nat.le_refl _)) floor (high:=N-1)
    (fun a => by have := limit a;omega) pos
  omega

theorem no_join (pos : 0<k) {tag : Nat → Fin k} (h : serves tag 0 N) : k≤N := by
  obtain ⟨B,_,_,u⟩ := h (fun _ => ⟨0,pos⟩) (fun _ w => by omega)
  exact Nat.zero_add k ▸ last_block pos (B:=B) (fun _ => Nat.zero_le _) (u _ (by omega))

theorem necessary (hk : 3≤k) {tag : Nat → Fin k} (h : serves tag n N) :
    price k n ≤ N := by
  cases n with
  | zero =>
    simpa [price] using no_join (by omega) h
  | succ t =>
    obtain ⟨a,_,_,⟨s,p,_,f⟩,_⟩ := ladder hk tag (show t < t+1 by omega)
    obtain ⟨B,r,q,u⟩ := h s p
    have e := f B r (fun i l => q i (by omega))
    refine last_block (B:=B) (by omega) ?_ (u _ (by omega))
    exact fun x => Nat.le_trans e (B.bottom t (by omega) x)

theorem exact_size (hk : 3≤k) (n N : Nat) :
    (∃ tag : Nat → Fin k, serves tag n N) ↔ price k n ≤ N :=
  ⟨fun ⟨_,h⟩ => necessary hk h, fun l =>
    ⟨periodic (by omega),longer (sufficient (by omega) n) l⟩⟩

theorem seventeen (N : Nat) :
    (∃ tag : Nat → Fin 17, serves tag 16 N) ↔ 529 ≤ N := by
  rw [exact_size (by decide)]
  rfl

theorem ten_bits (b : Nat) :
    (∃ tag : Nat → Fin 17, serves tag 16 (2^b)) ↔ 10 ≤ b := by
  rw [seventeen]
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro w
    have l := Nat.pow_le_pow_right (n:=2) (by decide) (show b≤9 by omega)
    omega
  · intro h
    exact Nat.le_trans (show 529 ≤ 2^10 by decide) (Nat.pow_le_pow_right (by decide) h)

theorem difference (k n : Nat) (hk : 1≤k) :
    price k n = Compact.length k n + n*(k-1) := by
  rw [price,Compact.length,Nat.succ_mul n,Nat.mul_left_comm n 2]
  omega

end Fixed
