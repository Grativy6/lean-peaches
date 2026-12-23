import CertifiedLeaf
import Distant
import StripeOrigin

noncomputable section
namespace Stripes.Frequency
open Density Stripes.Tree Window.Settling Polynomial Phase

variable {k a d c i m n N H : ℕ}

theorem in_word (lo : a < 2^d) (i : ℕ) :
    degree2 (onDisk a d (pole i)) = if i%2^d=a then 1 else 0 := by
  have iff : (2:ℤ)^d ∣ (pole i).eval (a:ℤ) ↔ i%2^d=a := by
    rw [pole,eval_sub,eval_X,eval_C,← Nat.cast_ofNat (n:=2),← Nat.cast_pow,
        ← Nat.modEq_iff_dvd]
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt lo]
  split
  · rename_i yes
    have dv := iff.mpr yes
    rw [pole,eval_sub,eval_X,eval_C] at dv
    obtain ⟨z,eq⟩ := dv
    have p : Layer (onDisk a d (pole i)) d 1 := by
      refine ⟨C z+X,?_,?_,?_⟩
      · rw [pole_term,eq,map_mul,mul_add]
      · intro bad
        have ord := congrArg natDegree bad
        rw [Polynomial.map_add,map_C,map_X,natDegree_C_add,natDegree_X,natDegree_zero] at ord
        contradiction
      · rw [Polynomial.map_add,map_C,map_X,natDegree_C_add,natDegree_X]
    exact p.degree
  · rename_i no
    obtain ⟨_,_,h⟩ := off_path (mt iff.mp no)
    exact h.degree

theorem sample_add (lo : a < 2^d) (i : ℕ) :
    samples (i+1) a d = samples i a d + degree2 (onDisk a d (pole (i+1))) := by
  rw [in_word lo]
  unfold samples rank
  by_cases above : a ≤ i
  · have iff : 2^d ∣ i-a+1 ↔ (i+1)%2^d=a := by
      rw [show i-a+1=i+1-a by omega,← Nat.modEq_iff_dvd' (by omega : a ≤ i+1)]
      unfold Nat.ModEq
      rw [Nat.mod_eq_of_lt lo,eq_comm]
    rw [ite_eq_left above,ite_eq_left (by omega : a ≤ i+1),show i+1-a=i-a+1 by omega,
        Nat.succ_div,if_congr iff rfl rfl]
    omega
  · by_cases eq : i+1=a
    · rw [eq]
      simp [Nat.mod_eq_of_lt lo,above]
    · have low : i+1 < 2^d := by omega
      rw [Nat.mod_eq_of_lt low]
      split_ifs <;> omega

theorem size_eq (k a d : ℕ) : size k a d = degree2 (onDisk a d (segment k k)) := by
  have ev (i : ℕ) (le : i ≤ k) :
      (cleared k).eval (i:ℤ) = (k.factorial:ℤ) * 2^i := by
    rw [cleared_at,Window.K.saturated _ _ le]
    push_cast
    rfl
  rw [size,disk,interpolate k (cleared k) (cleared_degree k).2.le ev,sign_invariant]

/-- Once the short polynomial is ready, each new degree and each new
    interpolation index go to the same disk, even above the final width. -/
theorem same_symbol (lo : a < 2^d) (start : Ready k a d c) (le : c ≤ k) :
    size k a d + samples c a d =
      samples k a d + degree2 (onDisk a d (segment k c)) := by
  have go (i : ℕ) (atLeast : c ≤ i) :
      Ready k a d i ∧ degree2 (onDisk a d (segment k i)) + samples c a d =
        samples i a d + degree2 (onDisk a d (segment k c)) := by
    induction i,atLeast using Nat.le_induction with
    | base => exact ⟨start,add_comm _ _⟩
    | succ j _ ih =>
      obtain ⟨now,eq⟩ := continue_step ih.1
      refine ⟨now,?_⟩
      rw [eq,sample_add lo]
      omega
  rw [size_eq]
  exact (go k le).2

/-- A statement that adds exactly over the two children. -/
def Settled (k N a d e t : ℕ) : Prop :=
  lost (cleared k) a d (N-d) + samples k a d + e = size k a d + t

theorem merge {e f u v : ℕ} (lower : d < N)
    (left : Settled k N a (d+1) e u)
    (right : Settled k N (a+2^d) (d+1) f v) :
    Settled k N a d (e+f) (u+v) := by
  unfold Settled at *
  rw [show N-d=N-(d+1)+1 by omega,lost,split_samples]
  have le := Stripes.split (cleared k) a d
  unfold size disk at *
  unfold loss
  omega

theorem shallow_merge (low : a < 2^d) (dh : d ≤ H) (hn : H ≤ N)
    (cap : degree2 (onDisk a d (segment k c)) ≤ 1)
    (last : ∀ y < 2^H, y%2^d=a →
      Settled k N y H (degree2 (onDisk y H (segment k c))) (samples c y H)) :
    Settled k N a d (degree2 (onDisk a d (segment k c))) (samples c a d) := by
  induction diff : H-d generalizing a d with
  | zero =>
    have eq : d=H := by omega
    subst H
    exact last _ low (Nat.mod_eq_of_lt low)
  | succ n ih =>
    have next : d+1 ≤ H := by omega
    have left : a < 2^(d+1) := by rw [pow_succ];omega
    have right : a+2^d < 2^(d+1) := by rw [pow_succ];omega
    have lift (y z : ℕ) (h : y%2^(d+1)=z) (z0 : z%2^d=a) : y%2^d=a := by
      rw [← Nat.mod_mod_of_dvd y (pow_dvd_pow _ (by omega : d ≤ d+1)),h,z0]
    have eq := (loss_zero_or_two_le (segment k c) a d).resolve_right (by omega)
    have l := ih left next (by omega)
      (fun y bound rem => last y bound (lift _ _ rem (Nat.mod_eq_of_lt low))) (by omega)
    have r := ih right next (by omega)
      (fun y bound rem => last y bound (lift _ _ rem (by rw [Nat.add_mod_right,Nat.mod_eq_of_lt low])))
      (by omega)
    rw [eq,split_samples]
    exact merge (by omega) l r

end Stripes.Frequency
