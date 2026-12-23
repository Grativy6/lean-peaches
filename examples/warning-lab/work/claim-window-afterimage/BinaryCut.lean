import Occupancy
noncomputable section
namespace Window.Spill
open Window.Addresses Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {a b d x y k : ℕ}

theorem cut (low : a<2^d) (x : ℕ) :
    x≡a [MOD 2^d] ↔ x≡a [MOD 2^(d+1)] ∨ x≡a+2^d [MOD 2^(d+1)] := by
  have lt := Nat.mod_lt x (Nat.two_pow_pos (d+1))
  have eq := Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 (Nat.le_succ d))
  rw [Nat.pow_succ] at lt eq
  simp only [Nat.ModEq,Nat.pow_succ,Nat.mod_eq_of_lt low,
    Nat.mod_eq_of_lt (by omega : a<2^d*2),Nat.mod_eq_of_lt (by omega : a+2^d<2^d*2)]
  by_cases small : x%(2^d*2)<2^d
  · rw [Nat.mod_eq_of_lt small] at eq
    omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega : x%(2^d*2)-2^d<2^d)] at eq
    omega

theorem partition (k b y : ℕ) (low : a<2^d) :
    (slice k b y a d).card =
      (slice k b y a (d+1)).card+(slice k b y (a+2^d) (d+1)).card := by
  have split : slice k b y a d =
      slice k b y a (d+1) ∪ slice k b y (a+2^d) (d+1) := by
    ext n
    rw [mem_slice,mem_union,mem_slice,mem_slice,cut low]
    tauto
  have apart : Disjoint (slice k b y a (d+1)) (slice k b y (a+2^d) (d+1)) := by
    rw [Finset.disjoint_left]
    intro n left right
    exact (first_new a d).2 ((mem_slice.mp left).2.1.symm.trans (mem_slice.mp right).2.1)
  rw [split,card_union_of_disjoint apart]

theorem root (k b y : ℕ) : slice k b y 0 0=states k b y := by
  ext n
  rw [mem_slice,states,mem_filter,mem_range]
  simp [Nat.ModEq,Nat.mod_one]

inductive Tree
  | branch (left right : Tree)
  | live (address bill residual slope : ℕ)
  | fixed (stop residual slope : ℕ)
  deriving Repr

def Locked (p : Plan) (a d h e t : ℕ) :=
  Separate p.S a d ∧ Quiet p.u p.v p.m a d e t ∧
  h+p.w=gapSum p.S a+e ∧ h+p.w<p.E

instance (p : Plan) (a d h e t : ℕ) : Decidable (Locked p a d h e t) := by
  unfold Locked;infer_instance

def accepts (p : Plan) : Tree → ℕ → ℕ → Bool
  | .branch l r, a, d => accepts p l a (d+1) && accepts p r (a+2^d) (d+1)
  | .live i h e t, a, d => decide (i≡a [MOD 2^d] ∧ Paid p i d h e t)
  | .fixed h e t, a, d => decide (Locked p a d h e t)

def Valid (k : ℕ) : Tree → ℕ → ℕ → Prop
  | .branch l r, a, d => Valid k l a (d+1) ∧ Valid k r (a+2^d) (d+1)
  | .live i h _ _, a, d => i≡a [MOD 2^d] ∧ Live k i d h
  | .fixed h _ _, a, d => Fixed k a d h

theorem verify {p : Plan} {Q T : R[X]} (law : Fits p Q T)
    (tree : Tree) (a d : ℕ) (ok : accepts p tree a d=true) : Valid p.k tree a d := by
  induction tree generalizing a d with
  | branch l r il ir =>
    simp only [accepts,Bool.and_eq_true] at ok
    exact ⟨il _ _ ok.1,ir _ _ ok.2⟩
  | live i h e t =>
    rw [accepts,decide_eq_true_eq] at ok
    exact ⟨ok.1,belongs law ok.2⟩
  | fixed h e t =>
    rw [accepts,decide_eq_true_eq] at ok
    rw [Valid]
    exact fun _ m => bounded_zone law ok.1 ok.2.1 ok.2.2.1 ok.2.2.2 m

end Window.Spill
