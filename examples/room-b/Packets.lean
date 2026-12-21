import Bundle

/- Keep the entire past through the first new gap. Ask how many
   allocations can be distinguished inside each arriving cell. -/
noncomputable section
namespace Packets
open GapWord Pattern Flow Hidden Earned Pairing Bundle Masks Finset
variable {μ : Tree} {w : Rates} {N D : ℕ} {z : Word}

structure keeps (μ : Tree) (w : Rates) (N D : ℕ) : Prop where
  shown : Shows μ w
  whole : ∀ n, Hidden.counted μ n D
  agreed : ∀ u : Word, u.length≤N+1 → μ u=weight w u

def held (μ : Tree) (D : ℕ) (u : Word) : ℝ := D * μ (false::u)

/-- At most two choices of how many to hold, for parents with the
    same two readings at the first new gap. -/
def tagged (μ : Tree) (N D : ℕ) :=
  ∀ v : Word, v.length=N+1 → bit (group v) (held μ D)

theorem price (a : optimal w 0 N D) : 0<(D:ℝ) := by
  exact_mod_cast (Report.bridge.mp a.1).2.1.1

theorem child (a : optimal w 0 N D) (l : z.length=N+1) (r : 0<GapWord.last z) (d : Bool) :
    D * weight w (d::z)=1 := by
  have g := in_range z
  rw [weight,List.length_cons,l,Copies.table a (by omega) _ (by rw [← l];exact in_range (d::z))]
  cases d <;> simp [GapWord.last,r.ne']

theorem two (a : optimal w 0 N D) (k : keeps μ w N D)
    (l : z.length=N+1) (r : 0<GapWord.last z) : D * μ z = 2 := by
  rw [k.agreed z l.le,cylinder a.1.1,mul_add,child a l r,child a l r]
  norm_num

theorem count (a : optimal w 0 N D) (k : keeps μ w N D)
    (l : z.length=N+1) (r : 0<GapWord.last z) :
    held μ D z=0 ∨ held μ D z=1 ∨ held μ D z=2 := by
  obtain ⟨i,x⟩ := (k.whole _).2 (false::z) rfl
  obtain ⟨j,y⟩ := (k.whole _).2 (true::z) rfl
  have eq := two a k l r
  rw [k.shown.fork z,mul_add,x,y] at eq
  have t : i+j=2 := by exact_mod_cast eq
  unfold held
  rw [x]
  rcases show i=0 ∨ i=1 ∨ i=2 by omega with g|g|g <;> rw [g] <;> norm_num

theorem ledger (a : optimal w 0 N D) (k : keeps μ w N D)
    (l : z.length=N+1) (r : 0<GapWord.last z) :
    valid (group z) (held μ D) := by
  have info (v : Word) (h : v∈group z) : v.length=N+1 ∧ 0<GapWord.last v :=
    ⟨(belongs h).1.trans l,r.trans_eq (belongs h).2.1.symm⟩
  refine ⟨fun v h => count a k (info v h).1 (info v h).2,?_⟩
  have eq : (∑ v∈group z, μ (false::v))=(∑ v∈group z, weight w (false::v)) := by
    have bound := (in_range z).trans (Nat.le_succ _)
    have e := (k.shown.totals _ _ (changes z) bound).trans
      ((canonical a.1.1).totals _ _ _ bound).symm
    rwa [holding _ _ _ (in_range z),sum_image (injective false).injOn,
      sum_image (injective false).injOn] at e
  unfold held
  rw [← mul_sum,eq,mul_sum]
  calc
    _ = ∑ _v∈group z, (1:ℝ) := sum_congr rfl fun v h => child a (info v h).1 (info v h).2 false
    _ = _ := by simp

theorem necessary (a : optimal w 0 N D) (k : keeps μ w N D) (t : tagged μ N D)
    (l : z.length=N+1) (r : 0<GapWord.last z) (d : Bool) (dead : μ (d::z)=0) :
    Even (group z).card := by
  apply Pairing.even (ledger a k l r) (t z l) (inside z)
  intro one
  have s := two a k l r
  rw [k.shown.fork z,mul_add] at s
  unfold held at one
  cases d
  · rw [dead,mul_zero] at one
    exact zero_ne_one one
  rw [dead,mul_zero] at s
  linarith only [s,one]

end Packets
