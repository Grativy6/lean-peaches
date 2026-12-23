import Crowding
noncomputable section
namespace Window.OddSurvey
open Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {k q v b w i n m : ℕ} {xs : List ℕ}

-- The ordinary product of absolute distances. A node omits itself.
def price (xs : List ℕ) (i : ℕ) :=
  (xs.map (fun j => if i=j then 1 else apart i j)).prod

theorem pay_distance (x y : ℕ) : (x:R)-y ∣ (apart x y:R) := by
  rcases le_total y x with p|p
  · rw [show apart x y=x-y by unfold apart;omega,Nat.cast_sub p]
  rw [show apart x y=y-x by unfold apart;omega,Nat.cast_sub p,←neg_sub (x:R) y]
  exact dvd_neg.mpr (dvd_refl _)

theorem pay_price (unique : xs.Nodup) (i : ℕ) :
    differences xs.toFinset i ∣ (price xs i:R) := by
  rw [price,←List.prod_toFinset _ unique,←Finset.prod_erase _ (a:=i) (by simp),Nat.cast_prod]
  apply Finset.prod_dvd_prod_of_dvd
  intro j hj
  rw [ite_eq_right (Ne.symm (mem_erase.mp hj).1)]
  exact pay_distance _ _

def Pass (k b v i : ℕ) (xs : List ℕ) :=
  clears i k (2^b) ∧ ¬2^(v+1) ∣ price xs i

instance (k b v i : ℕ) (xs : List ℕ) : Decidable (Pass k b v i xs) := by unfold Pass;infer_instance

def Pack (k b v : ℕ) (xs : List ℕ) :=
  xs.length=k ∧ xs.Nodup ∧ xs.all (fun i => decide (Pass k b v i xs))=true

instance (k b v : ℕ) (xs : List ℕ) : Decidable (Pack k b v xs) := by unfold Pack;infer_instance

theorem Pack.read (h : Pack k b v xs) (hi : i ∈ xs.toFinset) :
    2^b∣ways i k ∧ differences xs.toFinset i∣(2:R)^v := by
  have a : Pass k b v i xs := of_decide_eq_true ((List.all_eq_true.mp h.2.2) i
    (List.mem_toFinset.mp hi))
  exact ⟨(clears_iff _ _ _).mp a.1,dvd_trans (pay_price h.2.1 i) (small_dvd _ _ a.2)⟩

theorem scaled_value (depth : 2^w∣k.factorial) (eq : q+v=b+w)
    (matchrow : 2^b∣ways n k) : (2:R)^(q+v)∣(reports k).eval (n:R) := by
  rw [reports_at,cast_dvd,eq,pow_add,mul_comm]
  exact Nat.mul_dvd_mul depth matchrow

theorem Pack.cover (h : Pack k b v xs) (pos : 0 < k) (lo : 0 < q)
    (depth : 2^w∣k.factorial) (eq : q+v=b+w)
    (matchrow : 2^b∣ways n k) : ∃ a∈xs, n≡a [MOD 2^q] := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero lo.ne'
  have card := (List.toFinset_card_of_nodup h.2.1).trans h.1
  have result := covered_by (reports_monic k).1 (card.trans (reports_monic k).2.symm)
    (card_pos.mp (card.symm ▸ pos : 0<xs.toFinset.card))
    (fun _ l => (h.read l).2)
    (fun _ l => scaled_value depth eq (h.read l).1)
    (scaled_value depth eq matchrow)
  simpa using result

theorem Pack.short (h : Pack k b v xs) (pos : 0 < k) (lo : 0 < q)
    (depth : 2^w∣k.factorial) (eq : q+v=b+w)
    (matchrow : 2^b∣ways n k) (short : n<2^q) :
    ∃ a∈xs, n=a%2^q := by
  obtain ⟨a,ha,same⟩ := h.cover pos lo depth eq matchrow
  exact ⟨a,ha,(Nat.mod_eq_of_lt short).symm.trans same⟩

def Alone (xs : List ℕ) (q stop winner : ℕ) :=
    xs.all (fun a => decide (a%2^q < stop → a%2^q=winner))=true

instance (xs : List ℕ) (q stop winner : ℕ) : Decidable (Alone xs q stop winner) := by
  unfold Alone;infer_instance

theorem Pack.only (h : Pack k (2*k) v xs) (big : 5≤k) (odd : Odd k) (lo : 0 < q)
    (depth : 2^w∣k.factorial) (eq : q+v=2*k+w)
    (cap : Nat.lcmUpto k*2 ≤ m) (fits : m≤2^q) (alone : Alone xs q m (2*k+1))
    (n : ℕ) : Extra n k ↔ n=2*k+1 := by
  refine ⟨?_,fun e => e.symm ▸ halfway _⟩
  intro hit
  have small := (uniform_bound big odd hit).trans cap
  obtain ⟨a,ha,e⟩ := h.short (by omega) lo depth eq (halfway_divides _ _ hit) (by omega)
  have localRule : a%2^q<m → a%2^q=2*k+1 :=
    of_decide_eq_true ((List.all_eq_true.mp alone) _ ha)
  exact e.trans (localRule (by omega))

end Window.OddSurvey
