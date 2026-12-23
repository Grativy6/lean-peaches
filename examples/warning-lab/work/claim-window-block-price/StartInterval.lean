import WholeBlocks
noncomputable section
namespace Window.BlockPrice
open Window.PowerGap Finset

variable {N d B q a x y l r : ℕ}

def Fits (B N d q a x : ℕ) := Close B N (d*x^2) q a ∧ q.Coprime a

def Ends (B N d q a l r : ℕ) :=
  0<l ∧ l≤r ∧ 1≤B*a ∧ Fits B N d q a l ∧ Fits B N d q a r ∧
  ¬Fits B N d q a (l-1) ∧ ¬Fits B N d q a (r+1)

theorem left_mono (le : x≤y) :
    B*(a*(d*x^2))+d*x^2 ≤ B*(a*(d*y^2))+d*y^2 := by
  have h := Nat.mul_le_mul_left d (Nat.pow_le_pow_left le 2)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)) h

theorem right_mono (pos : 1≤B*a) (le : x≤y)
    (claim : B*(a*(d*y^2))≤B*(q*N)+d*y^2) :
    B*(a*(d*x^2))≤B*(q*N)+d*x^2 := by
  have h := Nat.mul_le_mul_left d (Nat.pow_le_pow_left le 2)
  have diff := Nat.le_mul_of_pos_left (d*y^2-d*x^2) pos
  rw [Nat.mul_sub,mul_assoc B a,mul_assoc B a] at diff
  have := Nat.mul_le_mul_left B (Nat.mul_le_mul_left a h)
  omega

theorem starts (p : Ends B N d q a l r) (x : ℕ) :
    Fits B N d q a x ↔ l≤x ∧ x≤r := by
  obtain ⟨pl,le,pos,⟨L,cop⟩,⟨R,_⟩,low,high⟩ := p
  have step {i j : ℕ} (lo : i≤x) (hi : x≤j)
      (f : Close B N (d*i^2) q a) (g : Close B N (d*j^2) q a) :
      Fits B N d q a x :=
    ⟨⟨L.positive,L.fits,f.below.trans (left_mono lo),right_mono pos hi g.above⟩,cop⟩
  refine ⟨fun t => ⟨?_,?_⟩,fun h => step h.1 h.2 L R⟩
  · by_contra! lt
    exact low ⟨⟨L.positive,L.fits,t.1.below.trans (left_mono (by omega : x≤l-1)),
      right_mono pos (by omega : l-1≤l) L.above⟩,cop⟩
  by_contra! lt
  exact high ⟨⟨R.positive,R.fits,R.below.trans (left_mono (by omega : r≤r+1)),
    right_mono pos (by omega : r+1≤x) t.1.above⟩,cop⟩

def Known (q : ℕ) (P S : ℕ → Prop) :=
  (∀ x, S x → P x) ∧ (∀ x y, S x → S y → x<y → x+q≤y)

def Used (s : Finset Step) (q a x : ℕ) := Step.mk x q a∈s

theorem trace {s : Finset Step} {X Y : ℕ} (v : Valid N d B X Y s) (q a : ℕ) :
    Known q (Fits B N d q a) (Used s q a) := by
  constructor
  · intro x h; exact (v.1 _ h).2.2
  intro x y hx hy lt;exact v.2 _ hx _ hy lt

end Window.BlockPrice
