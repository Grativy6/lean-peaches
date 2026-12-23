import ViewWidth

noncomputable section
namespace Stripes.View
open Density Finset Moments Window.Settling Phase
open scoped Classical

variable {k l d a D h n : ℕ}

/-- At the root query zero. Every subsequent list consists of both
    children of active parents from the first input only. -/
def ask (k D h : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | d+1 => layer k D h d ∪ (layer k D h d).image (· + 2^d)

theorem early (k D : ℕ) (lo : a < 2^d) (le : d ≤ h) : a ∈ ask k D h d := by
  cases d with
  | zero => simp [ask,show a=0 by rw [pow_zero] at lo;omega]
  | succ n =>
    have get (x) (h' : x < 2^n) : x ∈ layer k D h n :=
      mem_filter.mpr ⟨mem_range.mpr h',Or.inl le⟩
    rw [ask]
    rw [pow_succ] at lo
    by_cases bit : a < 2^n
    · exact mem_union_left _ (get a bit)
    · exact mem_union_right _ (mem_image.mpr ⟨a-2^n,get _ (by omega),by omega⟩)

theorem next_width (k : ℕ) (large : 4 ≤ h) (fit : tri D < 2^h)
    (late : h ≤ d) (lt : d < D) :
    (ask k D h (d+1)).card ≤ 4*cost D h+2 := by
  rw [ask]
  apply le_trans (card_union_le _ _)
  exact (Nat.add_le_add le_rfl card_image_le).trans (by have := width k large fit late lt.le;omega)

def Matches (k l D h : ℕ) : Prop :=
  ∀ d ≤ D, ∀ a ∈ ask k D h d, symbol k a d=symbol l a d

theorem same_keep (matchAt : Matches k l D h) (le : h ≤ D) :
    keep k D h=keep l D h := by
  ext a
  simp only [keep,mem_filter,mem_range]
  by_cases lo : a < 2^h
  · rw [matchAt h le a (early k D lo le_rfl)]
  · simp [lo]

theorem recover (large : 4 ≤ h) (fit : tri D < 2^h) (matchAt : Matches k l D h)
    (le : d ≤ D) (lo : a < 2^d) : symbol k a d=symbol l a d := by
  induction d generalizing a with
  | zero => exact matchAt _ le _ (early k D lo (Nat.zero_le _))
  | succ d ih =>
    have go (x : ℕ) (small : x < 2^d) :
        symbol k x (d+1)=symbol l x (d+1) ∧
        symbol k (x+2^d) (d+1)=symbol l (x+2^d) (d+1) := by
      by_cases active : Active k D h x d
      · have mem : x ∈ layer k D h d := mem_filter.mpr ⟨mem_range.mpr small,active⟩
        have both := matchAt _ le
        rw [ask] at both
        exact ⟨both _ (mem_union_left _ mem),both _ (mem_union_right _ (mem_image_of_mem _ mem))⟩
      · have late : h ≤ d := by unfold Active at active;omega
        have other : ¬Active l D h x d := by
          unfold Active at active ⊢
          rwa [← same_keep matchAt (by omega),← ih (by omega) small]
        obtain ⟨kx,ky,_⟩ := silent small large fit le active
        obtain ⟨lx,ly,_⟩ := silent small large fit le other
        exact ⟨kx.trans lx.symm,ky.trans ly.symm⟩
    rw [pow_succ] at lo
    by_cases left : a < 2^d
    · exact (go _ left).1
    · have eq := (go (a-2^d) (by omega)).2
      rwa [Nat.sub_add_cancel (by omega : 2^d ≤ a)] at eq

theorem recover_loss (large : 4 ≤ h) (fit : tri D < 2^h) (matchAt : Matches k l D h)
    (lt : d < D) (lo : a < 2^d) : loss (cleared k) a d=loss (cleared l) a d := by
  have eq := Flow.balance k lo
  rw [recover large fit matchAt lt.le lo,
    recover large fit matchAt lt (by rw [pow_succ];omega : a < 2^(d+1)),
    recover large fit matchAt lt (by rw [pow_succ];omega : a+2^d < 2^(d+1))] at eq
  exact Nat.add_right_cancel (Nat.add_right_cancel (eq.trans (Flow.balance l lo).symm))

theorem recover_total (large : 4 ≤ h) (fit : tri D < 2^h) (matchAt : Matches k l D h)
    (le : d+n ≤ D) (lo : a < 2^d) : lost (cleared k) a d n=lost (cleared l) a d n := by
  induction n generalizing d a with
  | zero => rfl
  | succ n ih =>
    exact join_losses _ _ (recover_loss large fit matchAt (by omega) lo)
      (ih (by omega) (by rw [pow_succ];omega)) (ih (by omega) (by rw [pow_succ];omega))

/-- No relation between the two input lengths or low bits is needed.
    The bound concerns all indices, including disks beyond k and l. -/
theorem reconstruct (large : 4 ≤ h) (fit : tri D < 2^h) (matchAt : Matches k l D h) :
    SameView k l D :=
  ⟨fun _ le _ lo => recover large fit matchAt le lo,
   fun _ lt _ lo => recover_loss large fit matchAt lt lo,
   recover_total large fit matchAt (by simp) (by decide)⟩

end Stripes.View
