import QuickMask

noncomputable section
namespace Stripes.Left
open Expansion Finset
open scoped Classical

variable {m s n w r : ℕ}

def heads (m w r : ℕ) :=
  (range (2^(m-1))).filter fun t => Odd t ∧ strip m t w r

def zeroBand (m s r : ℕ) :=
  (range (2^(m-1))).filter fun t => zeros m t s r

def laterBands (m : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | n+1 => if 5 ≤ n+1 then laterBands m n ∪ zeroBand m (n+1) (n+1+6)
            else ∅

def remaining (m : ℕ) := (range (2^(m-1))).filter (openCase m)
def certified (m : ℕ) := (range (2^(m-1))).filter fun t => ¬openCase m t

theorem heads_size (late : 28 ≤ m) (w r : ℕ) :
    (heads m w r).card ≤ r*2^(m-11) := by
  let base := 2^(m-3)*w
  have step : r*2^(m-10)=2*(r*2^(m-11)) := by
    rw [show m-10=m-11+1 by omega,pow_succ]
    ring
  have fit (x : ℕ) (mem : x ∈ heads m w r) :
      x%2=1 ∧ base ≤ x ∧ x < base+2*(r*2^(m-11)) := by
    obtain ⟨_,odd,span⟩ := mem_filter.mp mem
    rw [strip_form late,step] at span
    exact ⟨Nat.odd_iff.mp odd,span⟩
  rw [← card_range (r*2^(m-11))]
  apply card_le_card_of_injOn (fun x => (x-base)/2)
  · intro x mem
    have := fit x mem
    apply mem_range.mpr
    change (x-base)/2 < r*2^(m-11)
    omega
  · intro x hx y hy eq
    change (x-base)/2 = (y-base)/2 at eq
    have := fit x hx
    have := fit y hy
    omega

theorem zero_size (pos : 1 ≤ s) (room : s+r ≤ m) :
    (zeroBand m s r).card ≤ 2^(m-r-1) := by
  let side := 2^(m-s)
  let target := range (2^(s-1)) ×ˢ range (2^(m-s-r))
  have size : target.card=2^(m-r-1) := by
    rw [show target=range (2^(s-1)) ×ˢ range (2^(m-s-r)) from rfl,
      card_product,card_range,card_range,← pow_add,show s-1+(m-s-r)=m-r-1 by omega]
  rw [← size]
  apply card_le_card_of_injOn (fun t => (t/side,t%side))
  · intro x hx
    obtain ⟨inside,offset⟩ := mem_filter.mp hx
    refine mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr offset⟩
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [← pow_add,show s-1+(m-s)=m-1 by omega]
    exact mem_range.mp inside
  intro x _ y _ eq
  have l : x/side=y/side := congrArg Prod.fst eq
  have r : x%side=y%side := congrArg Prod.snd eq
  have := Nat.div_add_mod x side
  rw [l,r,Nat.div_add_mod] at this
  exact this.symm

theorem later_member {t : ℕ} (first : 5 ≤ s) (le : s ≤ n)
    (mem : t ∈ zeroBand m s (s+6)) : t ∈ laterBands m n := by
  induction n,le using Nat.le_induction with
  | base =>
    cases s with
    | zero => omega
    | succ k => rw [laterBands,ite_eq_left first];exact mem_union_right _ mem
  | succ k _ ih =>
    rw [laterBands,ite_eq_left (by omega : 5 ≤ k+1)]
    exact mem_union_left _ ih

theorem later_size (first : 4 ≤ n) (room : 2*n+6 ≤ m) :
    (laterBands m n).card + 2^(m-n-7) ≤ 2^(m-11) := by
  induction n,first using Nat.le_induction with
  | base =>
    rw [laterBands,ite_eq_right (by decide : ¬ 5 ≤ 3+1),card_empty,zero_add,
      show m-4-7=m-11 by omega]
  | succ k ge ih =>
    have old := ih (by omega)
    rw [laterBands,ite_eq_left (by omega : 5 ≤ k+1)]
    have cost := (card_union_le (laterBands m k) (zeroBand m (k+1) (k+1+6))).trans
      (Nat.add_le_add_left (zero_size (by omega : 1 ≤ k+1) (by omega : (k+1)+(k+1+6) ≤ m)) _)
    have exp : m-(k+1+6)-1=m-(k+1)-7 := by omega
    rw [exp] at cost
    rw [show m-k-7=m-(k+1)-7+1 by omega,pow_succ] at old
    omega

theorem remaining_size (late : 28 ≤ m) :
    (remaining m).card+2^(m-m.log2-7) ≤ 32*2^(m-11) := by
  obtain ⟨above,depth⟩ := covers late
  have sub : remaining m ⊆ heads m 1 5 ∪ heads m 2 10 ∪ heads m 3 14 ∪
      zeroBand m 4 9 ∪ laterBands m m.log2 := by
    intro t mem
    obtain ⟨ok,piece⟩ := mem_filter.mp mem
    simp only [mem_union,heads,zeroBand,mem_filter,ok,true_and]
    rcases piece with ⟨odd,h|h|h⟩|h|⟨s,lo,hi,h⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨odd,h⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨odd,h⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨odd,h⟩))
    · exact Or.inl (Or.inr h)
    exact Or.inr (later_member lo hi (mem_filter.mpr ⟨ok,h⟩))
  have after := later_size above (by omega : 2*m.log2+6 ≤ m)
  have union_price {A B : Finset ℕ} {x y : ℕ} (a : A.card ≤ x) (b : B.card ≤ y) :
      (A ∪ B).card ≤ x+y := (card_union_le _ _).trans (Nat.add_le_add a b)
  have first := union_price (union_price (heads_size late 1 5) (heads_size late 2 10))
    (heads_size late 3 14)
  have next := zero_size (by decide : 1 ≤ 4) (by omega : 4+9 ≤ m)
  rw [show m-9-1=m-11+1 by omega,pow_succ] at next
  have upper := (card_le_card sub).trans
    (union_price (union_price first next) le_rfl)
  omega

theorem certified_size (late : 28 ≤ m) :
    31*2^(m-1) < 32*(certified m).card := by
  have count := card_filter_add_card_filter_not (s:=range (2^(m-1))) (openCase m)
  rw [card_range] at count
  change (remaining m).card+(certified m).card=2^(m-1) at count
  have upper := remaining_size late
  have := Nat.two_pow_pos (m-m.log2-7)
  have eq : 2^(m-1)=1024*2^(m-11) := by
    rw [show (1024:ℕ)=2^10 by decide,← pow_add,show 10+(m-11)=m-1 by omega]
  omega

theorem certified_full {t : ℕ} (late : 28 ≤ m) (mem : t ∈ certified m) :
    t ∈ Icc 1 (2^(m-1)) ∧ Full m t := by
  obtain ⟨range,closed⟩ := mem_filter.mp mem
  have top := (mem_range.mp range).le
  have live : t≠0 := by
    rintro rfl
    exact closed (Or.inr (Or.inl (by simp [zeros])))
  exact ⟨mem_Icc.mpr ⟨by omega,top⟩,Classical.byContradiction fun h => closed (must_open late top h)⟩

end Stripes.Left
