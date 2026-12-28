import PanelIdeal

namespace LastSign
open Peaches.Contact

def mag (p d a : ℕ) := p^d + p^(d+1)*a

theorem scale {k s : ℕ} (h : s<k) (p a : ℕ) :
    p^s * mag p (k-1-s) a = mag p (k-1) a ∧ p^s*p^(k-1-s)=p^(k-1) := by
  unfold mag
  rw [mul_add,←mul_assoc,←pow_add,←pow_add,show s+(k-1-s)=k-1 by omega,
    show s+(k-1-s+1)=k-1+1 by omega]
  exact ⟨rfl,rfl⟩

namespace Frame
variable {p : ℕ} (X : Frame p)

-- The input slopes are new integers, determined without the unknown sign.
def raw (r d : ℕ) (c : ℕ → ℕ) (t y : X.R) :=
  attainable X.ev (fun i => (mag p d (c i):X.R)) r r t y

def same (r d : ℕ) (c : ℕ → ℕ) :=
  ∀ y,X.raw r d c ((p:X.R)^d) y ↔ X.raw r d c (-((p:X.R)^d)) y

def possible (k b s : ℕ) (c : ℕ → ℕ) :=
  ∃ r,r ≤ k ∧ r ≤ b ∧ ¬X.same r (k-1-s) c

def padded (r d : ℕ) (c : ℕ → ℕ) := fun i => (p:X.R)^(d+1-r)*(c i:X.R)
theorem slopes {r d : ℕ} (h : r ≤ d+1) (c : ℕ → ℕ) :
    (fun i => (mag p d (c i):X.R)) = X.values r d (X.padded r d c) := by
  funext i
  unfold mag values padded
  push_cast
  rw [←mul_assoc,←pow_add,Nat.add_sub_of_le h]

theorem adjust {r d : ℕ} (h : r ≤ d+1) (c : ℕ → ℕ) :
    ∃ v, ∀ t y,X.raw r d c t y ↔ X.sees r d v t y := by
  let v := X.padded r d c
  have eq := X.slopes h c
  refine ⟨v,fun t y => ?_⟩
  rw [raw,eq]; rfl

theorem detect (unit : X.twoUnit) {r d : ℕ} (h : r ≤ d+1) (c : ℕ → ℕ) :
    X.same r d c ↔ r ≤ d := by
  obtain ⟨v,eq⟩ := X.adjust h c
  constructor
  · intro u
    by_contra! no
    have e : r=d+1 := by omega
    have test := u ((p:X.R)^d)
    rw [eq,eq,X.plus r d v,X.minus unit r d v,min_eq_right (by omega : d≤r),e] at test
    exact X.distinct d (test.mpr (dvd_refl _))
  · intro a y
    rw [eq,eq,X.plus r d v,X.minus unit r d v,min_eq_left a]

theorem control (Y : Frame 2) {r d : ℕ} (h : r ≤ d+1) (c : ℕ → ℕ) :
    Y.same r d c := by
  obtain ⟨v,eq⟩ := Y.adjust h c
  intro y
  rw [eq,eq,Y.plus r d v,Y.binary r d v,min_eq_left h]

-- Above threshold it suffices to ask a smaller panel with exactly k-s prior tests.
theorem trade (unit : X.twoUnit) {k s : ℕ} (h : s<k) (b : ℕ) (c : ℕ → ℕ) :
    X.possible k b s c ↔ k ≤ s+b := by
  constructor
  · rintro ⟨r,_,bound,fails⟩
    by_contra! small
    exact fails ((X.detect unit (by omega : r ≤ k-1-s+1) c).mpr (by omega))
  · intro paid
    exact ⟨k-s,by omega,by omega,fun h' =>
      absurd ((X.detect unit (by omega : k-s ≤ k-1-s+1) c).mp h') (by omega)⟩

theorem no_pair (Y : Frame 2) (k s : ℕ) (c : ℕ → ℕ) : ¬Y.possible k 1 s c := by
  rintro ⟨r,_,a,b⟩
  exact b (Y.control (by omega) c)

end Frame
end LastSign
