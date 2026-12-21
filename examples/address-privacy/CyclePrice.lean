import Alternation
import Orchard

/- Tightness for the repeating address order, and the minimum bits
   even if a different permanent reader might use fewer addresses. -/
namespace CyclePrice
open Shared Rotation Alternation Blocks
variable {k n N : Nat}

def endAt (B : Layout k n) (t : Nat) := B.site t (B.edge t)

theorem quotient_step (hk : 4≤k) {x y : Nat} {a b : Fin k}
    (xlab : x%k = a.val) (ylab : y%k = b.val)
    (ra : a=hi hk ∨ a=lo hk) (rb : b=hi hk ∨ b=lo hk)
    (different : a ≠ b) (gap : x+k ≤ y+1) :
    x/k+1+(if b=lo hk then 1 else 0) ≤ y/k := by
  have u := Nat.mod_add_div x k
  have v := Nat.mod_add_div y k
  rw [xlab] at u
  rw [ylab] at v
  rcases ra with rfl|rfl <;> rcases rb with rfl|rfl
  · contradiction
  · rw [ite_eq_left rfl]
    apply Nat.le_of_not_gt
    intro h
    have l := Nat.mul_le_mul_left k (show y/k≤x/k+1 by omega)
    rw [Nat.mul_succ] at l
    simp only [hi,lo] at u v
    omega
  · rw [ite_eq_right (Alternation.different hk)]
    apply Nat.le_of_not_gt
    intro h
    have l := Nat.mul_le_mul_left k (show y/k≤x/k by omega)
    simp only [hi,lo] at u v
    omega
  contradiction

theorem cycles (hk : 4≤k) (B : Layout k n)
    (r : reads (periodic (by omega)) B)
    (cost : Turns.uses B.edge n = Turns.uses (alternate hk) n)
    {t} (l : t<n) :
    t+1 + t/2 + (if t%2=1 ∧ B.edge t=lo hk then 1 else 0) ≤ endAt B t / k := by
  induction t with
  | zero =>
    have h := Gap.height B l (fun _ => Nat.zero_le _)
    have m : endAt B 0%k=(B.edge 0).val := congrArg Fin.val (r 0 (by omega) _)
    have u : endAt B 0 % k < k-1 := by
      rw [m]
      rcases only_two hk cost l with e|e <;> rw [e] <;> simp only [hi,lo] <;> omega
    change 0+k ≤ endAt B 0+1 at h
    have min : k≤endAt B 0 := by
      apply Nat.le_of_not_gt
      intro w
      rw [Nat.mod_eq_of_lt w] at u
      omega
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using min)
  | succ t ih =>
    have p : t<n := by omega
    have init := ih p
    have e := spaced B (show 2≤k by omega) t l
    have g := quotient_step hk (x:=endAt B t) (y:=endAt B (t+1))
      (congrArg Fin.val (r t (by omega) (B.edge t)))
      (congrArg Fin.val (r (t+1) (by omega) (B.edge (t+1))))
      (only_two hk cost p) (only_two hk cost l) e (Gap.room B l)
    by_cases low : B.edge (t+1) = lo hk
    · simp only [ite_eq_left low] at g
      split <;> omega
    have high : B.edge (t+1)=hi hk := (only_two hk cost l).resolve_right low
    have old : B.edge t=lo hk := (only_two hk cost p).resolve_left
      (fun eq => e (eq.trans high.symm))
    simp [old] at init
    simp [low]
    split at init <;> omega

theorem bill (hk : 4≤k) {B : Layout k (n+1)}
    (r : reads (periodic (by omega)) B)
    (cost : Turns.uses B.edge (n+1) = Turns.uses (alternate hk) (n+1)) :
    bound k (n+1) ≤ endAt B n + k := by
  have m := cycles hk B r cost (show n<n+1 by omega)
  have l : endAt B n%k=(B.edge n).val := congrArg Fin.val (r _ (by omega) _)
  have e := Nat.mod_add_div (endAt B n) k
  rw [l,Nat.mul_comm k] at e
  rw [bound,show n+1-1=n by omega,show n+1+1+n/2+1=n+1+n/2+1+1 by omega,
    Nat.succ_mul (n+1+n/2+1),Nat.succ_mul (n+1+n/2)]
  rcases only_two hk cost (show n<n+1 by omega) with high|low
  · have u := Nat.mul_le_mul_right k (show n+1+n/2 ≤ endAt B n / k by omega)
    rw [high] at e
    simp only [hi] at e
    omega
  · have odd : n%2=1 := by
      have ne : n%2 ≠ 0 := fun even => Alternation.different hk
        ((odd_end hk (spaced B (by omega)) cost even).symm.trans low)
      omega
    rw [ite_eq_left ⟨odd,low⟩] at m
    have u := Nat.mul_le_mul_right k m
    rw [Nat.succ_mul (n+1+n/2)] at u
    rw [low] at e
    simp only [lo] at e
    omega

theorem necessary (hk : 4≤k) (h : supports (periodic (by omega : 0<k)) (n+1) N) :
    bound k (n+1) ≤ N := by
  have pos : 0<k := by omega
  obtain ⟨D,u,g,q⟩ := h _ (Frontier.realized (valid hk (n+1))).1
  let B := Meter.found D pos
  have finish : ∀ t, t≤n+1 → ∀ a, Meter.final D a (B.site t a) :=
    fun t v a => Meter.forced D pos a
      ((contains B a (Nat.le_refl _) _).mpr ⟨t,v,rfl⟩)
  have r : reads (periodic pos) B := fun t v a => q _ _ (finish t v a)
  have cost := prescribed (show 2≤k by omega) u
  exact Nat.le_trans (bill hk r cost)
    (Fixed.last_block (B:=B) pos (B.bottom n (by omega))
      (fun a => g a _ (finish _ (Nat.le_refl _) a)))

theorem price_iff (hk : 4≤k) (n N : Nat) :
    supports (periodic (by omega : 0<k)) (n+1) N ↔ bound k (n+1) ≤ N := by
  refine ⟨necessary hk,?_⟩
  intro l c g
  obtain ⟨D,u,v,w⟩ := periodic_reader (by omega) n c g
  exact ⟨D,u,fun a z p => Nat.lt_of_lt_of_le (v a z p) l,w⟩

theorem four_twenty_three (N : Nat) :
    supports (periodic (k:=17) (by decide)) 16 N ↔ 423≤N :=
  price_iff (by decide) 15 N

theorem nine_bits (b : Nat) :
    (∃ tag : Nat → Fin 17, supports tag 16 (2^b)) ↔ 9≤b := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨D,p,q,_⟩ := h (fun _ => 17) ((Exposure.uniform (by decide) 16 17).mpr (by decide))
    exact (Orchard.physical_bits b).mp ⟨D,p,q⟩
  · intro l
    exact ⟨_,(four_twenty_three _).mpr (Nat.le_trans
      (show 423≤2^9 by decide) (Nat.pow_le_pow_right (by decide) l))⟩

end CyclePrice
