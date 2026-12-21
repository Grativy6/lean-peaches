import Dyadic

/- The observer knows the total mass of each arm over a fixed
   change count, even without knowing how that mass is spread. -/
noncomputable section
namespace Totals
open GapWord Pattern Flow Hidden Earned Masks Finset
variable {μ : Tree} {w : Rates} {N D : ℕ}

def hc (μ : Tree) (p : Word) := μ (true::false::p)
def ch (μ : Tree) (p : Word) := μ (false::true::p)

theorem hc_cell (h : Shows μ w) (law : Law w) (r f : ℕ) (l : r≤N) :
    (∑ p∈fibre N r f, hc μ p) = ∑ _p∈fibre N r f, w (N+2) (N+2) := by
  have one := h.totals (N+1) r f (by omega)
  have two := h.totals (N+2) r f (by omega)
  rw [holding _ _ _ l,sum_image (injective false).injOn,cell] at one
  rw [holding (N+1) _ _ (by omega),holding _ _ _ l,sum_image (injective false).injOn,
    sum_image (injective false).injOn,cell] at two
  have eq : (∑ p∈fibre N r f, μ (false::p)) =
      (∑ p∈fibre N r f, μ (false::false::p)) + ∑ p∈fibre N r f, hc μ p := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun p _ => h.fork (false::p))
  rw [one,two,Flow.split law (N+1) r (by omega),mul_add] at eq
  rw [sum_const,nsmul_eq_mul,number _ _ _ l]
  linarith only [eq]

theorem hc_total (h : Shows μ w) (law : Law w) (N f : ℕ) :
    (∑ p∈byCount N f, hc μ p) = ∑ _p∈byCount N f, w (N+2) (N+2) := by
  have map : ∀ p∈byCount N f, GapWord.last p ∈ range (N+1) := by
    intro p e
    exact mem_range.mpr (Nat.lt_succ_of_le ((in_range p).trans_eq ((by_count _ _ _).mp e).1))
  rw [← sum_fiberwise_of_maps_to map,← sum_fiberwise_of_maps_to map (fun _ => w (N+2) (N+2))]
  refine sum_congr rfl fun r g => ?_
  have slice : (byCount N f).filter (fun p => GapWord.last p=r)=fibre N r f := by
    ext p
    rw [mem_filter,by_count,member]
    tauto
  rw [slice]
  exact hc_cell h law r f (Nat.le_of_lt_succ (mem_range.mp g))

theorem ch_total (h : Shows μ w) (a : optimal w 0 N D) (f : ℕ) :
    (∑ p∈byCount N f, ch μ p) = ∑ _p∈byCount N f, w (N+2) (N+2) := by
  have t := h.totals (N+2) (N+1) (f+1) (by omega)
  rw [holding _ _ _ le_rfl,moving,sum_image (injective false).injOn,
    sum_image (injective true).injOn,cell,ways] at t
  have eq : w (N+2) (N+1)=w (N+2) (N+2) := by
    apply mul_left_cancel₀ (Packets.price a).ne'
    rw [Copies.table a (by omega) _ (by omega),Copies.table a (by omega) _ le_rfl]
    simp
  rw [sum_const,nsmul_eq_mul,total_count]
  rw [eq] at t
  exact t

end Totals
