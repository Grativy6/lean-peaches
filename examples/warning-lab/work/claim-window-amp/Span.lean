import Anchor
import Stretch
namespace Window.Amp
open Window.K

-- The test is stated on a proposed natural number x. Neither side
-- of these checks uses the unknown sum at row n.
def Left (k n x : ℕ) := ∀ i : Fin (k+1),
    ((n-i.val:ℕ):ℤ) ∣ (L k:ℤ)*((x:ℤ)-2^i.val)
def Right (k n x a : ℕ) := ∀ j : Fin (a+1),
    ((n+j.val:ℕ):ℤ) ∣ (L k:ℤ)*((x:ℤ)-shade k j.val)
def Agrees (k n x a : ℕ) := Left k n x ∧ Right k n x a

instance (k n x : ℕ) : Decidable (Left k n x) := by unfold Left;infer_instance
instance (k n x a : ℕ) : Decidable (Right k n x a) := by unfold Right;infer_instance
instance (k n x a : ℕ) : Decidable (Agrees k n x a) := by unfold Agrees;infer_instance

def distance (x y : ℕ) := ((x:ℤ)-y).natAbs

theorem ref_zero (x y : ℕ) : distance x y=0 ↔ x=y := by
  simp [distance,sub_eq_zero]

theorem honest (k n a : ℕ) (le : k≤n) : Agrees k n (ways n k) a :=
  ⟨fun i => positive_anchor (Nat.le_of_lt_succ i.isLt) le,fun _ => negative_anchor _ _ _⟩

theorem match_anchor {q x y : ℕ} {w z : ℤ}
    (h : (q:ℤ) ∣ w*((x:ℤ)-z)) (e : (q:ℤ) ∣ w*((y:ℤ)-z)) :
    q ∣ w.natAbs * distance x y := by
  have d := Int.natAbs_dvd_natAbs.mpr (dvd_sub h e)
  rw [←mul_sub,sub_sub_sub_cancel_right,Int.natAbs_mul] at d
  exact d

theorem every_factor {k n x y a : ℕ} (h : Agrees k n x a) (e : Agrees k n y a)
    (i : ℕ) (small : i≤k+a) : n+a-i ∣ L k*distance x y := by
  rcases le_or_gt a i with lo|lo
  · let j : Fin (k+1) := ⟨i-a,by omega⟩
    rw [show n+a-i=n-j.val by dsimp [j];omega]
    exact match_anchor (h.1 j) (e.1 j)
  · let j : Fin (a+1) := ⟨a-i,by omega⟩
    rw [show n+a-i=n+j.val by dsimp [j];omega]
    exact match_anchor (h.2 j) (e.2 j)

theorem separation {k n x y a : ℕ} (lo : k<n)
    (h : Agrees k n x a) (e : Agrees k n y a) :
    mass (n+a) (k+a) ∣ L k*distance x y :=
  common_mass _ _ _ (by omega) (every_factor h e)

theorem near_distance {k n x y : ℕ} (a : Near k n x) (b : Near k n y) :
    gap k n*distance x y < k*top k n := by
  have ax := a.1
  have ay := b.1
  unfold distance
  rcases le_total x y with l|l
  · exact (Nat.mul_le_mul_left _ (by omega : ((x:ℤ)-y).natAbs ≤ y-top k n)).trans_lt b.2
  · exact (Nat.mul_le_mul_left _ (by omega : ((x:ℤ)-y).natAbs ≤ x-top k n)).trans_lt a.2

theorem near_short {k n x y : ℕ} (far : 3*k≤n+1)
    (a : Near k n x) (b : Near k n y) : distance x y < top k n := by
  have le : k≤gap k n := by unfold gap;omega
  exact Nat.lt_of_mul_lt_mul_left
    ((Nat.mul_le_mul_right (distance x y) le).trans_lt (near_distance a b))

theorem large_enough {k n x y a : ℕ} (lo : k<n)
    (h : Agrees k n x a) (e : Agrees k n y a)
    (small : L k*distance x y < mass (n+a) (k+a)) : x=y := by
  by_contra ne
  have pos := Nat.pos_of_ne_zero (mt (ref_zero x y).mp ne)
  exact small.not_ge (Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos _) pos) (separation lo h e))

theorem decode {k n x : ℕ} (hk : 0<k) (lo : 3*k<n) :
    Near k n x ∧ Agrees k n x (2*k) ↔ x=ways n k := by
  have real := true_near n k hk (by omega)
  refine ⟨fun ⟨a,h⟩ => ?_,fun e => e.symm ▸ And.intro real (honest _ _ _ (by omega))⟩
  apply large_enough (by omega : k<n) h (honest _ _ _ (by omega))
  rw [show k+2*k=3*k by omega]
  exact (Nat.mul_lt_mul_of_pos_left (near_short (by omega) a real) (Nat.lcmUpto_pos k)).trans_le
    (sufficient_mass n k lo)

end Window.Amp
