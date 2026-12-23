import SampleAddress

noncomputable section
namespace Stripes.SquareTest
open Finset Expansion
open scoped Classical
open Window.Roots (places)

variable {b m q s i w n t : ℕ}

/-- All permitted labels (i,w) with i below 2^n. For samples of
    binary length s+1, the admissible blocks run just through 2^(s+1-q)-1. -/
def labels (q : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => ∅
  | n+1 => labels q n ∪ (Ico (2^n) (2^(n+1)) ×ˢ Ico 1 (2^(n+1-q)))

theorem below_labels (low : n ≤ q) : labels q n = ∅ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [labels,ih (by omega),Nat.sub_eq_zero_of_le low]

theorem label_limit (mem : (i,w) ∈ labels q n) : i < 2^n := by
  induction n with
  | zero => simp [labels] at mem
  | succ n ih =>
    rw [labels] at mem
    rcases mem_union.mp mem with left|right
    · exact (ih left).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    · exact (mem_Ico.mp (mem_product.mp right).1).2

theorem label_member (low : q ≤ i.log2) (under : i.log2 < n) (pos : 0 < w)
    (hi : w < 2^(i.log2-q+1)) (live : i ≠ 0) : (i,w) ∈ labels q n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [labels,mem_union]
    by_cases lt : i.log2 < n
    · exact Or.inl (ih lt)
    have eq : n=i.log2 := by omega
    subst n
    refine Or.inr (mem_product.mpr ⟨mem_Ico.mpr ⟨Nat.log2_self_le live,Nat.lt_log2_self⟩,
      mem_Ico.mpr ⟨pos,?_⟩⟩)
    rwa [show i.log2+1-q=i.log2-q+1 by omega]

theorem label_step (q n : ℕ) :
    (labels q (n+1)).card=(labels q n).card+2^n*(2^(n+1-q)-1) := by
  have sep : Disjoint (labels q n) (Ico (2^n) (2^(n+1)) ×ˢ Ico 1 (2^(n+1-q))) := by
    apply disjoint_left.mpr
    rintro ⟨i,w⟩ left right
    exact (label_limit left).not_ge (mem_Ico.mp (mem_product.mp right).1).1
  rw [labels,card_union_of_disjoint sep,card_product,Nat.card_Ico,Nat.card_Ico,
    pow_succ,mul_two,Nat.add_sub_cancel]

/-- The exact number of candidate labels per starting side, with the
    subtractions cleared. Each label can describe at most one multiplier. -/
theorem label_total (le : q ≤ n) :
    3*(labels q n).card+3*2^n=2^q+2*2^n*2^(n-q) := by
  induction n,le using Nat.le_induction with
  | base => rw [below_labels le_rfl,card_empty,Nat.sub_self,pow_zero];ring
  | succ n hi ih =>
    have pos := Nat.two_pow_pos (n+1-q)
    have eq := Nat.sub_add_cancel (show 1 ≤ 2^(n+1-q) by omega)
    rw [label_step,pow_succ,show n+1-q=n-q+1 by omega,pow_succ]
    rw [show n+1-q=n-q+1 by omega,pow_succ] at eq
    nlinarith only [ih,congrArg (2^n*·) eq]

theorem each_label (late : 28 ≤ m) (small : b ≤ 1) (low : 2 ≤ q)
    (hi : q ≤ m.log2) (mem : t ∈ missing m q b) :
    ∃ l ∈ labels q (m.log2+1), Sample m q b l.1 l.2 t := by
  obtain ⟨range,loss⟩ := mem_filter.mp mem
  have fit := (mem_Icc.mp range).2
  obtain ⟨a,i,z,u,tr,base⟩ := witness late small low hi fit loss
  obtain ⟨w,_,_,_,sample⟩ := tr.sample base fit
  have live : i ≠ 0 := by have := tr.new;omega
  exact ⟨(i,w),label_member sample.beginAt (by have := sample.limit;omega)
    sample.pos sample.maxBlock live,sample⟩

theorem count_side (late : 28 ≤ m) (small : b ≤ 1) (low : 2 ≤ q) (hi : q ≤ m.log2) :
    (missing m q b).card ≤ (labels q (m.log2+1)).card := by
  choose! label active read using fun t mem => each_label (t:=t) late small low hi mem
  apply card_le_card_of_injOn label
  · exact fun _ mem => active _ mem
  intro t first x next eq
  have one := read t first
  rw [eq] at one
  exact unique_sample late low one (read x next)

theorem count_both (late : 28 ≤ m) (low : 2 ≤ q) (hi : q ≤ m.log2) :
    (losses m q).card ≤ 2*(labels q (m.log2+1)).card := by
  rw [union,two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (count_side late (by decide) low hi)
    (count_side late (by decide) low hi))

theorem count_at (late : 28 ≤ m) (low : 2 ≤ q) (hi : q ≤ m.log2) :
    3*(losses m q).card+6*2^(m.log2+1) ≤ 2*2^q+4*2^(m.log2+1)*blocks m q := by
  have total := label_total (show q ≤ m.log2+1 by omega)
  have both := count_both late low hi
  rw [blocks,show m.log2-q+1=m.log2+1-q by omega]
  rw [mul_assoc 4]
  rw [mul_assoc 2 (2^(m.log2+1))] at total
  omega

theorem half_count (late : 28 ≤ m) :
    3*(losses m 2).card+12*2^m.log2 ≤ 4*(2^m.log2)^2+8 := by
  have high := (covers late).1
  have actual := count_at late (by decide : 2 ≤ 2) (by omega)
  have size : 2*blocks m 2=2^m.log2 := by
    rw [blocks,← pow_succ',show m.log2-2+1+1=m.log2 by omega]
  have pair : 4*2^(m.log2+1)*blocks m 2 = 4*(2^m.log2)^2 := by
    rw [pow_succ,sq,show 4*(2^m.log2*2)*blocks m 2=4*(2^m.log2*(2*blocks m 2)) by ring,
      size]
  rw [pair,pow_succ] at actual
  omega

theorem half_range (late : 28 ≤ m) : extent m 2 = 2^(m-1) := by
  rw [extent,show m-2+1=m-1 by omega]

theorem half_limit (late : 28 ≤ m) :
    ((Icc 1 (2^(m-1))).filter fun t => ¬Full m t).card ≤
      4*(2^m.log2-1)*(2^m.log2-2)/3 := by
  have hi := half_count late
  rw [losses,half_range late] at hi
  have top := Nat.pow_le_pow_right (by decide : 0 < 2) (covers late).1
  have one := Nat.sub_add_cancel (show 1 ≤ 2^m.log2 by omega)
  have two := Nat.sub_add_cancel (show 2 ≤ 2^m.log2 by omega)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
  have eq : 4*(2^m.log2-1)*(2^m.log2-2)+12*2^m.log2=4*(2^m.log2)^2+8 := by
    have a := congrArg (fun x => x*(2^m.log2-2)) one
    have b := congrArg (fun x => 2^m.log2*x) two
    nlinarith only [a,b,two]
  omega

end Stripes.SquareTest
