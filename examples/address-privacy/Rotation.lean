import ReversePlan

/- A permanent reader for unordered agreements. Pick the orientation
   of each plan before using the same periodic layout as Shared. -/
namespace Rotation
open Shared ReversePlan Blocks
variable {k n N : Nat}

theorem residue (pos : 0<k) {a b : Nat} (l : a<b) (e : periodic pos a=periodic pos b) :
    a+k≤b := by
  have eq := congrArg Fin.val e
  change a%k=b%k at eq
  have x := Nat.mod_add_div a k
  have y := Nat.mod_add_div b k
  have h : a/k < b/k := by
    apply Nat.lt_of_not_ge
    intro z
    have v := Nat.mul_le_mul_left k z
    omega
  have v := Nat.mul_le_mul_left k (show a/k+1 ≤ b/k from h)
  rw [Nat.mul_succ] at v
  omega

theorem nearest (pos : 0<k) {a : Fin k} {x p} (l : p≤x) (tag : periodic pos x=a) :
    align p a ≤ x := by
  apply Nat.le_of_not_gt
  intro h
  have v := residue pos h (tag.trans (tag_at pos p a).symm)
  have u := (interval p a).2
  omega

theorem marker (pos : 0<k) (a : Fin k) (r : Nat) :
    periodic pos ((r+1)*k + score a - 1) = a := by
  unfold score
  rw [Nat.succ_mul]
  apply Fin.ext
  by_cases e : a.val+1 < k
  · rw [Nat.mod_eq_of_lt e,show r*k+k+(a.val+1)-1=r*k+k+a.val by omega]
    simp [periodic,Nat.add_mod,Nat.mod_eq_of_lt a.isLt]
  · have q : a.val+1=k := by omega
    rw [q,Nat.mod_self,Nat.add_zero,show r*k+k-1=r*k+a.val by omega]
    simp [periodic,Nat.add_mod,Nat.mod_eq_of_lt a.isLt]

theorem mark (pos : 0<k) (s : Nat → Fin k) (t : Nat) :
    start s (t+1) + 1 ≤ (t+drops s t+1)*k + score (s t) := by
  induction t with
  | zero =>
    have h := nearest pos (p:=start s 0+(k-1))
      (x:=(0+1)*k+score (s 0)-1) (by simp only [start];omega) (marker pos _ _)
    rw [start,show drops s 0 = 0 by rfl]
    simp only [Nat.zero_add,Nat.one_mul] at *
    omega
  | succ t ih =>
    let r := t+1+drops s (t+1)
    have u : start s (t+1) + (k-1) ≤ (r+1)*k+score (s (t+1))-1 := by
      have cap : score (s t) < k := Nat.mod_lt _ pos
      have eq : r+1=t+drops s t+1+1+fall (s t) (s (t+1)) := by
        unfold r
        rw [drops];omega
      rw [eq,Nat.add_mul,Nat.succ_mul (t+drops s t+1)]
      unfold fall
      split
      · rw [Nat.zero_mul];omega
      rw [Nat.one_mul];omega
    have v := nearest pos u (marker pos _ _)
    change start s (t+1+1)+1 ≤ (r+1)*k + score (s (t+1))
    rw [start]
    have g : k ≤ (r+1)*k := by rw [Nat.succ_mul];omega
    omega

def bound (k n : Nat) := (n+1+(n-1)/2+1)*k-2

theorem cover (pos : 0<k) {s : Nat → Fin k} (h : Turns.legal s (n+1))
    (small : drops s n ≤ n/2) :
    ∀ t, t≤n+1 → ∀ a, (layout pos h).site t a < bound k (n+1) := by
  have v := mark pos s n
  have m := Nat.mul_le_mul_right k (show n+drops s n+1 ≤ n+n/2+1 by omega)
  have cap : score (s n) < k := Nat.mod_lt _ pos
  have last : ∀ a, (layout pos h).site (n+1) a < bound k (n+1) := by
    intro a
    change slot s (n+1) (n+1) a < _
    have u := (interval (start s (n+1)) a).2
    rw [slot,ite_eq_right (by omega),bound,
      show n+1-1=n by omega, show n+1+1+n/2+1=n+n/2+1+1+1 by omega,
      Nat.succ_mul (n+n/2+1+1),Nat.succ_mul (n+n/2+1)]
    omega
  intro t l a
  by_cases e : t=n+1
  · subst t
    exact last a
  exact Nat.lt_of_le_of_lt (crosses _ (by omega) (Nat.le_refl _) a a) (last a)

def supports (tag : Nat → Fin k) (n N : Nat) :=
  ∀ c, Capacity.feasible (k:=k) n c →
    ∃ D : Meter.Device k n, Meter.fits D c ∧ Meter.sized D N ∧
      ∀ a z, Meter.final D a z → tag z=a

theorem periodic_reader (hk : 2≤k) (n : Nat) :
    supports (periodic (by omega : 0<k)) (n+1) (bound k (n+1)) := by
  intro c h
  have pos : 0<k := by omega
  obtain ⟨s,w,g⟩ := (Turns.criterion hk _ _).mpr h
  obtain ⟨u,p,e,m⟩ := cheaper w
  let B := layout pos p
  refine ⟨Print.device B,?_,?_,fun _ _ h => decoded (B:=B)
    (fun t _ => label pos u (n+1) t) h⟩
  · rw [Print.budget]
    intro a
    change n+1+1 ≤ c a + Turns.uses u (n+1) a
    rw [e]
    have v := g a
    unfold Capacity.demand at v
    omega
  · intro a z r
    obtain ⟨t,l,q⟩ := (contains _ _ (Nat.le_refl _) _).mp (Print.visible B r)
    rw [← q]
    exact cover pos p m t l a

end Rotation
