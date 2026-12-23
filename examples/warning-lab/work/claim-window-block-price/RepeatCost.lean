import WholeBlocks
import Spacing
noncomputable section
namespace Window.BlockPrice
open Window.PowerGap Finset

variable {N d B X Y V q a : ℕ} {s : Finset Step}

theorem gap_limited (p : Panel N d B (B+1) X Y V)
    (u : Valid N d B X Y s) (hq : 0<q) (ha : 0<a) :
    ((s.filter fun i => i.length=q).filter fun i => i.rise=a).card ≤ 2*Y/B/a/q+1 := by
  let t := (s.filter fun i => i.length=q).filter fun i => i.rise=a
  have read (i : Step) (hi : i∈t) :
      i∈s ∧ i.length=q ∧ i.rise=a ∧ i.start∈Ico X Y ∧
      Close B N (d*i.start^2) q a := by
    obtain ⟨m,r⟩ := mem_filter.mp hi
    obtain ⟨mem,e⟩ := mem_filter.mp m
    obtain ⟨l,h,w,_⟩ := u.1 _ mem
    exact ⟨mem,e,r,mem_Ico.mpr ⟨l,by omega⟩,by rwa [e,r] at w⟩
  rcases t.eq_empty_or_nonempty with zero|ne
  · change t.card≤_;rw [zero,card_empty];exact Nat.zero_le _
  obtain ⟨first,hf,mn⟩ := exists_min_image t Step.start ne
  let bin := fun i : Step => (i.start-first.start)/q
  have range_ok : Set.MapsTo bin (↑t) ↑(range (2*Y/B/a/q+1)) := by
    intro i hi
    obtain ⟨_,_,_,loc,cl⟩ := read i hi
    have pl := (mem_Ico.mp loc).1
    have lim := squeezed_distance (read _ hf).2.2.2.2 cl p.modPos
      (p.left.trans_le pl) (mn _ hi) (mem_Ico.mp loc).2.le
    rw [mem_coe,mem_range]
    apply Nat.lt_succ_of_le
    apply Nat.div_le_div_right
    rw [Nat.le_div_iff_mul_le ha,Nat.le_div_iff_mul_le (by have := p.long;omega : 0<B)]
    rwa [mul_comm _ B,mul_comm _ a]
  have lt (i j : Step) (hi : i∈t) (hj : j∈t) (earlier : i.start<j.start) :
      bin i<bin j := by
    have h := u.2 _ (read _ hi).1 _ (read _ hj).1 earlier
    rw [(read _ hi).2.1] at h
    have low := mn _ hi
    have hit : (i.start-first.start)+q≤j.start-first.start := by omega
    have e := Nat.div_le_div_right (c:=q) hit
    rw [Nat.add_div_right _ hq] at e
    exact e
  have inj : Set.InjOn bin ↑t := by
    intro i hi j hj eq
    rcases lt_trichotomy i.start j.start with l|e|g
    · exact (lt _ _ hi hj l).ne eq |>.elim
    · obtain ⟨_,l,r,_⟩ := read _ hi
      obtain ⟨_,m,h,_⟩ := read _ hj
      cases i;cases j;simp only at *;congr <;> omega
    exact (lt _ _ hj hi g).ne eq.symm |>.elim
  exact (card_le_card_of_injOn bin range_ok inj).trans_eq (card_range _)

theorem all_cost (p : Panel N d B (B+1) X Y V) (u : Valid N d B X Y s) :
    s.card≤B*V+∑ q∈Icc 1 B,∑ a∈Icc 1 V,2*Y/B/a/q := by
  have iqual : Set.MapsTo Step.length ↑s ↑(Icc 1 B) := by
    intro i hi
    have t := (u.1 _ hi).2.2.1
    exact mem_Icc.mpr ⟨t.positive,t.fits⟩
  have localCost (q : ℕ) (hq : 0<q) :
      (s.filter fun i => i.length=q).card≤V+∑ a∈Icc 1 V,2*Y/B/a/q := by
    have rises : Set.MapsTo Step.rise ↑(s.filter fun i => i.length=q) ↑(Icc 1 V) := by
      intro i hi
      obtain ⟨l,h,w,_⟩ := u.1 _ (mem_filter.mp hi).1
      exact mem_Icc.mpr (window p (mem_Ico.mpr ⟨l,by have := w.positive;omega⟩) w
        (Nat.lt_succ_of_le w.fits))
    rw [card_eq_sum_card_fiberwise rises]
    apply le_trans (sum_le_sum (fun a ha => gap_limited p u hq (mem_Icc.mp ha).1))
    rw [sum_add_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,smul_eq_mul,mul_one,add_comm]
  rw [card_eq_sum_card_fiberwise iqual]
  apply le_trans (sum_le_sum (fun q hq => localCost q (mem_Icc.mp hq).1))
  rw [sum_add_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,smul_eq_mul]

theorem total_cost (p : Panel N d B (B+1) X Y V) (u : Valid N d B X Y s)
    {i j : ℕ} (bi : B<2^i) (vj : V<2^j) :
    s.card ≤ B*V+i*(j*(2*Y/B)) := by
  apply le_trans (all_cost p u)
  rw [sum_comm]
  apply Nat.add_le_add_left
  apply le_trans _ (Nat.mul_le_mul_left i (Window.FactorGap.harmonic vj (2*Y/B)))
  rw [mul_sum]
  exact sum_le_sum (fun _ _ => Window.FactorGap.harmonic bi _)

end Window.BlockPrice
