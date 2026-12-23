import NearbyLoss

noncomputable section
namespace Stripes.Expansion
open Finset
open scoped Classical

variable {m q t : ℕ}

def extent (m q : ℕ) := 2^(m-q+1)
def blocks (m q : ℕ) := 2^(m.log2-q+1)
def fringe (m q : ℕ) := 2^(m+2-2^q)

def losses (m q : ℕ) := (Icc 1 (extent m q)).filter fun t => ¬ Full m t

theorem block_size (hi : q ≤ m.log2) :
    extent m q=blocks m q*length m := by
  have low : m.log2 ≤ m := by
    by_cases z : m=0
    · subst m;decide
    · exact Nat.lt_two_pow_self.le.trans (Nat.log2_self_le z)
  rw [extent,blocks,length,← pow_add,show m.log2-q+1+(m-m.log2)=m-q+1 by omega]

theorem small_tail (upper : t ≤ extent m q) (ok : Necessary m q t) :
    ∃ z u : ℕ, 0 < z ∧ 0 < u ∧ t=length m*z+u ∧ u < fringe m q := by
  obtain ⟨hi,z,u,nz,nu,eq,low⟩ := ok
  refine ⟨z,u,nz,nu,eq,?_⟩
  have upper' : (2^q+1)*t ≤ 2^(m+2) := by
    have half : 2^q+1 ≤ 2^(q+1) := by
      have := Nat.two_pow_pos q
      rw [pow_succ];omega
    apply (Nat.mul_le_mul half upper).trans
    rw [extent,← pow_add,show q+1+(m-q+1)=m+2 by omega]
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(2^q))
  rw [fringe,← pow_add,Nat.add_sub_of_le (by omega : 2^q ≤ m+2)]
  exact low.trans_le upper'

/-- Off the initial small part of each later block the two
    neighbouring counts are guaranteed in the larger range as well. -/
theorem near_edge (late : 28 ≤ m) (lo : 2 ≤ q) (hi : q ≤ m.log2)
    (long : m.log2+2 ≤ 2^q) (fit : t ≤ extent m q) (loss : ¬Full m t) :
    0 < t/length m ∧ t/length m < blocks m q ∧
    0 < t%length m ∧ t%length m < fringe m q := by
  obtain ⟨z,u,nz,nu,eq,low⟩ := small_tail fit (either late lo hi fit loss)
  have narrow : fringe m q ≤ length m :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : m+2-2^q ≤ m-m.log2)
  have lt := low.trans_le narrow
  have pos : 0 < length m := Nat.two_pow_pos _
  have rem : t%length m=u := by
    rw [eq,add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]
  have part : t/length m=z := by
    rw [eq,add_comm,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt lt,zero_add]
  rw [block_size hi] at fit
  have smaller : t < blocks m q*length m := by
    by_contra! bad
    have equal := fit.antisymm bad
    rw [equal,Nat.mul_mod_left] at rem
    omega
  exact ⟨by omega,(Nat.div_lt_iff_lt_mul pos).mpr smaller,by omega,by omega⟩

theorem sliver (late : 28 ≤ m) (lo : 2 ≤ q) (hi : q ≤ m.log2)
    (long : m.log2+2 ≤ 2^q) :
    (losses m q).card ≤ (blocks m q-1)*(fringe m q-1) := by
  let target := Ico 1 (blocks m q) ×ˢ Ico 1 (fringe m q)
  have size : target.card=(blocks m q-1)*(fringe m q-1) := by
    rw [show target=Ico 1 (blocks m q) ×ˢ Ico 1 (fringe m q) from rfl,
      card_product,Nat.card_Ico,Nat.card_Ico]
  rw [← size]
  apply card_le_card_of_injOn (fun i => (i/length m,i%length m))
  · intro i mem
    obtain ⟨base,loss⟩ := mem_filter.mp mem
    obtain ⟨a,b,c,d⟩ := near_edge late lo hi long (mem_Icc.mp base).2 loss
    exact mem_product.mpr ⟨mem_Ico.mpr ⟨a,b⟩,mem_Ico.mpr ⟨c,d⟩⟩
  · intro x _ y _ same
    have l : x/length m=y/length m := congrArg Prod.fst same
    have r : x%length m=y%length m := congrArg Prod.snd same
    have eq := Nat.div_add_mod x (length m)
    rw [l,r,Nat.div_add_mod] at eq
    exact eq.symm

end Stripes.Expansion
