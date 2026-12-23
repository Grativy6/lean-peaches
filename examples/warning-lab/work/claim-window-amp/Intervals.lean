import Outside
namespace Window.Amp
open Window.K Window.Warning

-- Number of natural values admitted by Near. The top term itself is
-- excluded. The upper inequality is strict even at an integer endpoint.
def width (k n : ℕ) := (k*top k n-1) / gap k n

theorem width_rule {k n : ℕ} (hk : 0<k) (far : 2*k≤n) (x : ℕ) :
    Near k n x ↔ top k n<x ∧ x≤top k n+width k n := by
  have g : 0<gap k n := by unfold gap;omega
  have t : 0<top k n := by rw [top_eq];exact Nat.choose_pos (by omega)
  have p := Nat.mul_pos hk t
  unfold Near width
  rw [←Nat.sub_le_iff_le_add' (a:=x),Nat.le_div_iff_mul_le g,mul_comm (x-top k n)]
  omega

theorem width_pos {k n : ℕ} (hk : 0<k) (far : 2*k≤n) : 0<width k n := by
  have h := (width_rule hk far _).mp (true_near _ _ hk far)
  omega

theorem smaller {k n x y : ℕ} (hk : 0<k) (far : 2*k≤n)
    (a : Near k n x) (b : Near k n y) : distance x y < width k n := by
  have := (width_rule hk far _).mp a
  have := (width_rule hk far _).mp b
  unfold distance
  omega

theorem width_lt {k n : ℕ} (hk : 0<k) (far : 3*k<n) : width k n<top k n := by
  have l : k≤gap k n := by unfold gap;omega
  have p : 0<top k n := by rw [top_eq];exact Nat.choose_pos (by omega)
  rw [width,Nat.div_lt_iff_lt_mul (by omega),mul_comm (top k n)]
  exact (Nat.sub_lt (Nat.mul_pos hk p) (by omega)).trans_le (Nat.mul_le_mul_right _ l)

theorem no_extension {k n : ℕ} (hk : 0<k) (far : 3*k<n)
    (afford : L k*k ≤ (n-k)*gap k n) {x : ℕ} :
    Near k n x ∧ Left k n x ↔ x=ways n k := by
  refine ⟨fun ⟨a,h⟩ => ?_,fun e => e.symm ▸ And.intro (true_near n k hk (by omega))
    (honest k n 0 (by omega)).1⟩
  have both : Agrees k n x 0 := by
    refine ⟨h,?_⟩
    intro j
    have z : j.val=0 := by omega
    simpa only [z,Nat.add_zero,at_zero,Fin.val_zero,Nat.sub_zero,pow_zero] using h ⟨0,by omega⟩
  apply large_enough (by omega : k<n) both (honest _ _ _ (by omega))
  rw [Nat.add_zero,Nat.add_zero,mass,←top_eq]
  apply Nat.lt_of_mul_lt_mul_left (a:=gap k n)
  calc
    _ = L k*(gap k n*distance x (ways n k)) := by ring
    _ < L k*(k*top k n) := Nat.mul_lt_mul_of_pos_left
      (near_distance a (true_near _ _ hk (by omega))) (Nat.lcmUpto_pos _)
    _ ≤ _ := by rw [←mul_assoc];exact (Nat.mul_le_mul_right _ afford).trans_eq (by ring)

end Window.Amp
