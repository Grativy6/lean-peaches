import AtLength
namespace Window.Census
open Window.K Window.Cover Finset

-- First depth at which every refinement of the all-zero reading
-- has this cardinality. Only positive public precision is meaningful.
def Settled (k J c : ℕ) : Prop :=
  0 < J ∧ Flat k J J c ∧ ∀ b, 0<b → b < J → ¬Flat k b b c

theorem first {k J B c : ℕ} (pos : 0<J) (le : J≤B) (cert : ProofAt k J B c)
    (edge : J=1 ∨ now k (J-1) 0 ≠ c) : Settled k J c := by
  refine ⟨pos,plateau le cert,?_⟩
  intro b p l h
  have e := edge.resolve_left (by omega)
  exact e ((now_exact _ _ _).trans (h (J-1) (by omega) 0 (dvd_zero _)))

theorem unique {k J K c d : ℕ} (u : Settled k J c) (v : Settled k K d) :
    J=K ∧ c=d := by
  have eq := (u.2.1 (max J K) (le_max_left _ _) 0 (dvd_zero _)).symm.trans
    (v.2.1 _ (le_max_right _ _) _ (dvd_zero _))
  subst d
  exact ⟨le_antisymm (le_of_not_gt fun lt => u.2.2 K v.1 lt v.2.1)
    (le_of_not_gt fun lt => v.2.2 J u.1 lt u.2.1),rfl⟩

theorem private_iff (k b y bits : ℕ) (hk : 0<k) (pos : 0<b) :
    Given k b y bits ↔ width (now k b y) ≤ bits := by
  cases b with
  | zero => omega
  | succ b => rw [given_iff _ _ _ _ hk,now_exact,width_iff]

theorem settled_price {k J c : ℕ} (set : Settled k J c) (hk : 0<k) (b y bits : ℕ)
    (above : J ≤ b) (low : 2^J ∣ y) : Given k b y bits ↔ width c ≤ bits := by
  rw [private_iff _ _ _ _ hk (lt_of_lt_of_le set.1 above),now_exact,set.2.1 b above y low]

theorem transfer (k b y : ℕ) (hy : y < 2^b) :
    now k (b+1) y + now k (b+1) (y+2^b) = 2*now k b y := by
  simp only [now_exact]
  exact (fork k b y hy).symm

theorem at_most_one (k b y : ℕ) (hy : y < 2^b) :
    width (now k (b+1) y) ≤ width (now k b y)+1 ∧
    width (now k (b+1) (y+2^b)) ≤ width (now k b y)+1 := by
  have h := transfer k b y hy
  have z := (width_iff (now k b y) _).mp (le_refl _)
  rw [width_iff,width_iff,Nat.pow_succ]
  omega

theorem price_sum (k b y : ℕ) (hy : y < 2^b) :
    width (now k b y) ≤ max (width (now k (b+1) y)) (width (now k (b+1) (y+2^b))) := by
  have h := transfer k b y hy
  let n := max (width (now k (b+1) y)) (width (now k (b+1) (y+2^b)))
  have a : now k (b+1) y ≤ 2^n := (width_iff _ _).mp (le_max_left _ _)
  have c : now k (b+1) (y+2^b) ≤ 2^n := (width_iff _ _).mp (le_max_right _ _)
  exact (width_iff _ n).mpr (by omega)

end Window.Census
