import Slice

/- H positions and f changes. Keep just those changed positions
   which are within m forward positions (counting zero) from every
   changed origin. A long enough quiet stretch supplies one. -/
namespace QuietArc
open Finset RingJob Selection Origin Slice
open scoped Fin.NatCast
variable {h f m : ℕ} [NeZero h]

def cost (h f : ℕ) := h - (h-1)/f

def candidate (w : Word h) (m : ℕ) (i : Fin h) :=
  w i=true ∧ ∀ j, w j=true → (i-j).val < m

instance dec (w : Word h) (m : ℕ) (i : Fin h) : Decidable (candidate w m i) := by
  unfold candidate
  infer_instance

omit [NeZero h] in
theorem arithmetic (p : 0<f) (l : f<h) :
    1 ≤ cost h f ∧ cost h f < h ∧ f*((h-1)/f)<h := by
  have hi := Nat.div_le_self (h-1) f
  have lo : 1 ≤ (h-1)/f := (Nat.le_div_iff_mul_le p).mpr (by omega)
  have z := Nat.mul_div_le (h-1) f
  unfold cost
  omega

omit [NeZero h] in
theorem distance {a b : Fin h} (l : b.val≤a.val) :
    (a-b).val=a.val-b.val := by
  rw [Fin.val_sub,show h-b.val+a.val=(a.val-b.val)+h by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

/-- If d windows per change cannot cover the ring, some address is
    at least d steps after every changed mark, with wraparound. -/
theorem gap {w : Word h} {d} (l : changes w*d<h) :
    ∃ z : Fin h, ∀ j, w j=true → d≤(z-j).val := by
  let inputs := (lit w) ×ˢ range d
  let endpoint := fun p : Fin h × ℕ => p.1 + (p.2:Fin h)
  have small : (inputs.image endpoint).card < (univ : Finset (Fin h)).card := by
    apply Nat.lt_of_le_of_lt card_image_le
    rw [card_univ,Fintype.card_fin]
    dsimp only [inputs]
    rw [card_product,card_range]
    exact l
  obtain ⟨z,_,g⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨z,?_⟩
  intro j hit
  by_contra! fail
  apply g
  apply mem_image.mpr
  refine ⟨(j,(z-j).val),mem_product.mpr ⟨Slice.member.mpr hit,mem_range.mpr fail⟩,?_⟩
  dsimp only [endpoint]
  rw [Fin.natCast_eq_mk (z-j).isLt]
  simp

theorem finds {w : Word h} (r : domain f w) (p : 0<f) (l : f<h) :
    ∃ i, candidate w (cost h f) i := by
  have small := (arithmetic p l).2.2
  obtain ⟨z,g⟩ := gap (w:=w) (d:=(h-1)/f) (by rwa [r.2])
  obtain ⟨i,a,v⟩ := exists_min_image (lit w) (fun j => (z-j).val)
    (show (lit w).Nonempty from ⟨0,Slice.member.mpr r.1.1⟩)
  have hit := Slice.member.mp a
  have far := g i hit
  refine ⟨i,hit,?_⟩
  intro j u
  have e := distance (v j (Slice.member.mpr u))
  change (z-j-(z-i)).val=_ at e
  rw [sub_sub_sub_cancel_left] at e
  unfold cost
  omega

theorem valid {w : Word h} {i} (x : candidate w m i) (l : m<h) (n : 2≤h) :
    edge w i := by
  refine ⟨x.1,?_⟩
  cases e : w (i+1) with
  | false => rfl
  | true =>
    have q := x.2 _ e
    have one : (1:Fin h).val=1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
    have ne : (1:Fin h)≠0 := by
      intro t
      rw [t,Fin.val_zero] at one
      omega
    rw [show i-(i+1)=(-1:Fin h) by simp,Fin.val_neg,ite_eq_right ne,one] at q
    omega

theorem shifts (w : Word h) (s i : Fin h) (m : ℕ) :
    candidate (move w s) m i ↔ candidate w m (s+i) := by
  constructor
  · rintro ⟨e,p⟩
    refine ⟨e,?_⟩
    intro j hit
    have v := p (j-s) (by simpa [move])
    rw [show i-(j-s)=s+i-j by rw [sub_sub_eq_add_sub,add_comm]] at v
    exact v
  · rintro ⟨e,p⟩
    refine ⟨e,?_⟩
    intro j hit
    have v := p (s+j) hit
    rwa [add_sub_add_left_eq_sub] at v

end QuietArc
