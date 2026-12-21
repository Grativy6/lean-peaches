import Caps

/- A signed change of the retained level, after each actual closing.
   Account for it by subtracting it from the outgoing contents. -/
noncomputable section
namespace Wake
open Travel Bucket Drain Tubes Leaky Cross

def kick (t u z : ℝ) : ℝ := if 0 < release 25 t u then z else 0

def level (f : ℝ) (t z : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 =>
    let u := speed * level f t z i + f
    keep 25 (t i) u + kick (t i) u (z i)

def incoming (f : ℝ) (t z : ℕ → ℝ) (i : ℕ) := speed * level f t z i + f
def waste (f : ℝ) (t z : ℕ → ℝ) (i : ℕ) :=
  release 25 (t i) (incoming f t z i) - kick (t i) (incoming f t z i) (z i)

theorem step (f : ℝ) (t z : ℕ → ℝ) (i : ℕ) :
    level f t z (i+1) = keep 25 (t i) (incoming f t z i) +
      kick (t i) (incoming f t z i) (z i) := by rw [level];rfl

theorem conservation (f : ℝ) (t z : ℕ → ℝ) (i : ℕ) :
    level f t z (i+1) + waste f t z i = incoming f t z i := by
  rw [step,waste,keep];ring

/-- A deliberately larger test range than the collision thresholds.
    Every operation still has to be paid for in contents. -/
def guarded (z : ℕ → ℝ) := ∀ i, |z i| ≤ 0.0000001
def pad (x : Box) : Box := ⟨x.l-100000,x.u+100000⟩
def room (i : ℕ) (x : Box) : Bool :=
  (safe (plan i) x && decide (100000 ≤ (out 25 1000 x).l)) &&
  (decide (plan i = .dry) || decide (1000000005000 ≤ x.l))

def scan (p : ℕ) : ℕ → ℕ → Box → Bool
  | 0, _, _ => true
  | n+1, i, x =>
    let y := raw splitRate p x
    room i y && scan p n (i+1) (pad (out 25 1000 y))

theorem certificate : scan A 17 0 point = true ∧ scan B 17 0 point = true := by
  decide +kernel

theorem pad_ok {x : Box} {y z : ℝ} (hx : holds x y) (lo : 100000 ≤ x.l)
    (hz : |z| ≤ 0.0000001) : holds (pad x) (y+z) := by
  obtain ⟨p,q⟩ := hx
  obtain ⟨l,r⟩ := abs_le.mp hz
  unfold holds pad
  dsimp only
  rw [Nat.cast_sub lo,Nat.cast_add]
  norm_num only [S,Nat.cast_ofNat] at *
  constructor <;> linarith

theorem enough {i : ℕ} {t u z : ℝ} {x : Box} (ok : room i x = true)
    (hx : holds x u) (ht : |t-1| ≤ rate 1000) (hz : |z| ≤ 0.0000001) :
    region (plan i) t u ∧ 0 ≤ release 25 t u - kick t u z ∧
    holds (pad (out 25 1000 x)) (keep 25 t u + kick t u z) := by
  obtain ⟨pair,qty⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨br,st⟩ := Bool.and_eq_true_iff.mp pair
  have reg := safe_region br hx ht
  have h := ht
  norm_num [rate,S,abs_le] at h
  have pos : 0 ≤ u := nonneg_of_mul_nonneg_right
    (le_trans (Nat.cast_nonneg _) hx.1) scale_pos
  have b := release_bound (by norm_num : (0:ℝ) ≤ 25)
    (show 25*(1-t) ≤ 1 by linarith [h.1]) pos (by linarith [h.1])
  have hp : 0 ≤ keep 25 t u := sub_nonneg.mpr b.2
  have stepBox : holds (out 25 1000 x) (keep 25 t u) := by
    have d := out_ok (g:=25) (h:=1000) ht hx (by norm_num only [Nat.cast_ofNat]; exact hp)
    norm_num only [Nat.cast_ofNat] at d
    exact d
  have zeroOr : |kick t u z| ≤ 0.0000001 := by
    unfold kick
    split
    · exact hz
    · norm_num
  refine ⟨reg,?_,pad_ok stepBox (of_decide_eq_true st) zeroOr⟩
  unfold kick
  split
  · rename_i move
    have m := (behavior reg).1.mp move
    have q : 1000000005000 ≤ x.l := by
      simpa [m] using qty
    have l := (show (1000000005000:ℝ) ≤ x.l by exact_mod_cast q).trans hx.1
    norm_num only [S,Nat.cast_ofNat] at l
    rw [sub_nonneg,release,le_min_iff]
    have j := (abs_le.mp hz).2
    constructor <;> linarith [h.2,le_max_right (0:ℝ) (u-t)]
  · linarith [b.1]

theorem scan_ok {p n i : ℕ} {x : Box} {t z : ℕ → ℝ} {f : ℝ}
    (ht : permitted t) (hz : guarded z) (hf : (p:ℝ) ≤ S*f ∧ S*f ≤ (p:ℝ)+1)
    (good : scan p n i x = true) (beginning : holds x (level f t z i))
    {j : ℕ} (l : i ≤ j) (r : j < i+n) :
    region (plan j) (t j) (incoming f t z j) ∧
    0 ≤ waste f t z j ∧ 0 ≤ level f t z (j+1) := by
  induction n generalizing i x with
  | zero => omega
  | succ n ih =>
    obtain ⟨now,more⟩ := Bool.and_eq_true_iff.mp good
    have rawBound : holds (raw splitRate p x) (incoming f t z i) := raw_ok hf beginning
    obtain ⟨br,bill,box⟩ := enough now rawBound (ht i) (hz i)
    rw [← step] at box
    rcases l.eq_or_lt with e|h
    · subst j
      exact ⟨br,bill,nonneg_of_mul_nonneg_right
        (le_trans (Nat.cast_nonneg _) box.1) scale_pos⟩
    · exact ih more box h (by omega)

theorem stable {t z : ℕ → ℝ} {f : ℝ} (ht : permitted t) (hz : guarded z)
    (hf : source f) {j : ℕ} (hi : j < 17) :
    region (plan j) (t j) (incoming f t z j) ∧
    0 ≤ waste f t z j ∧ 0 ≤ level f t z (j+1) := by
  have start : holds point (level f t z 0) := by simp [level,point,holds]
  rcases hf with rfl|rfl
  · exact scan_ok ht hz price_a certificate.1 start (Nat.zero_le j) hi
  · exact scan_ok ht hz price_b certificate.2 start (Nat.zero_le j) hi

theorem same_bill {t z : ℕ → ℝ} {f : ℝ} (ht : permitted t) (hz : guarded z)
    (hf : source f) {j : ℕ} (hi : j < 17) :
    0 < release 25 (t j) (incoming f t z j) ↔ stroke j = true := by
  rw [stroke,decide_eq_true_eq]
  exact (behavior (stable ht hz hf hi).1).1

end Wake
