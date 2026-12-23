import BlockReadings

noncomputable section
namespace Stripes.SquareTest
open Expansion Center Slide Finset
open Window.Roots (places)
open scoped Classical

variable {m q b t : ℕ}

def tickets (m q : ℕ) :=
  Ico (2^q) (2^(m.log2+1)) ×ˢ Ico 1 (blocks m q)

def potential (m q b : ℕ) :=
  (tickets m q).filter fun pair => ∃ u, Compatible m q b pair.1 pair.2 u

def missing (m q b : ℕ) :=
  (Icc 1 (extent m q)).filter fun t => (places (row b m t)).card ≠ row b m t

def maximum (m q : ℕ) :=
  2*((2^(m.log2+1)-2^q)*(blocks m q-1))

theorem possible (s : Scope m q) (small : b ≤ 1) (mem : t ∈ missing m q b) :
    ∃ i z u a, Trace m q b t a i z u ∧ (i,z) ∈ tickets m q ∧ Compatible m q b i z u := by
  obtain ⟨range,loss⟩ := mem_filter.mp mem
  have fit := (mem_Icc.mp range).2
  obtain ⟨a,i,z,u,tr,low⟩ := witness s.late small (by have := s.lo;omega) s.hi fit loss
  obtain ⟨block,ok⟩ := tr.container s fit low
  exact ⟨i,z,u,a,tr,mem_product.mpr ⟨mem_Ico.mpr ⟨low,tr.short⟩,block⟩,ok⟩

/-- One multiplier at most per compatible pair of sample and block,
    whether or not the block number is odd. -/
theorem inject (s : Scope m q) (small : b ≤ 1) :
    (missing m q b).card ≤ (potential m q b).card := by
  have pick (t : ℕ) (mem : t ∈ missing m q b) :
      ∃ pair : ℕ × ℕ, ∃ u, pair ∈ tickets m q ∧
        t=length m*pair.2+u ∧ Compatible m q b pair.1 pair.2 u := by
    obtain ⟨i,z,u,a,tr,ticket,ok⟩ := possible s small mem
    exact ⟨(i,z),u,ticket,tr.form,ok⟩
  choose! pair off hit using pick
  apply card_le_card_of_injOn pair
  · intro t mem
    exact mem_filter.mpr ⟨(hit _ mem).1,_,(hit _ mem).2.2⟩
  intro t ht w hw eq
  obtain ⟨_,left,one⟩ := hit t ht
  obtain ⟨inside,right,two⟩ := hit w hw
  rw [eq] at left one
  have same := one_offset s (mem_product.mp inside).2 one two
  exact left.trans ((congrArg (length m*(pair w).2+·) same).trans right.symm)

theorem by_side (s : Scope m q) (small : b ≤ 1) :
    (missing m q b).card ≤ (2^(m.log2+1)-2^q)*(blocks m q-1) := by
  have sub : potential m q b ⊆ tickets m q := filter_subset _ _
  apply ((inject s small).trans (card_le_card sub)).trans
  rw [tickets,card_product,Nat.card_Ico,Nat.card_Ico]

theorem union (m q : ℕ) :
    losses m q=missing m q 0 ∪ missing m q 1 := by
  ext t
  rw [losses,missing,missing,mem_filter,mem_union,mem_filter,mem_filter]
  simp only [Full,row,zero_add,ne_eq,add_comm 1 (2^m*t)]
  tauto

theorem together (s : Scope m q) :
    (losses m q).card ≤ (potential m q 0).card+(potential m q 1).card ∧
    (losses m q).card ≤ maximum m q := by
  rw [union,maximum,two_mul]
  exact ⟨(card_union_le _ _).trans (Nat.add_le_add (inject s (by decide : 0 ≤ 1))
      (inject s (by decide : 1 ≤ 1))),
    (card_union_le _ _).trans (Nat.add_le_add (by_side s (by decide : 0 ≤ 1))
      (by_side s (by decide : 1 ≤ 1)))⟩

theorem all_second (late : 28 ≤ m) :
    (losses m m.log2).card ≤ 2^(m.log2+1) := by
  have line : Scope m m.log2 :=
    ⟨late,(covers late).1,le_rfl,Nat.mul_le_pow (by decide) _⟩
  have total := (together line).2
  rw [maximum,blocks,Nat.sub_self,zero_add,pow_one,show (2:ℕ)-1=1 from rfl,
    mul_one,pow_succ,mul_two,Nat.add_sub_cancel] at total
  rwa [pow_succ']

theorem full_band (late : 32 ≤ m) : Scope m (band m) := by
  have lower := (Nat.le_log2 (by omega : m≠0)).mpr (by omega : 2^5 ≤ m)
  obtain ⟨_,hi,small,_⟩ := enough (by omega : 28 ≤ m)
  refine ⟨by omega,?_,hi,small⟩
  by_contra! h
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : band m ≤ 3)
  omega

theorem broad_bound (late : 32 ≤ m) :
    (losses m (band m)).card ≤ maximum m (band m) :=
  (together (full_band late)).2

theorem polynomial (late : 32 ≤ m) :
    (losses m (band m)).card*m.log2 ≤ 4*m^2 := by
  have s := full_band late
  have count : blocks m (band m)*m.log2 ≤ m := by
    have high := Nat.mul_le_mul_left (2^(m.log2-band m)) s.size
    have limit := (Nat.pow_sub_mul_pow 2 s.hi).le.trans (Nat.log2_self_le (by omega))
    rw [blocks,pow_succ,mul_assoc]
    exact high.trans limit
  have max : 2^(m.log2+1) ≤ 2*m := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega))
  apply (Nat.mul_le_mul_right _ (broad_bound late)).trans
  rw [maximum,mul_assoc,mul_assoc]
  apply (Nat.mul_le_mul_left 2 (Nat.mul_le_mul ((Nat.sub_le _ _).trans max)
    ((Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans count))).trans
  exact le_of_eq (by ring)

end Stripes.SquareTest
