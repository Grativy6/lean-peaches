import LitWindows

noncomputable section
namespace Stripes.Group3
open Stripes.Left Expansion Finset
open scoped Classical

variable {m n t : ℕ}

def later (m : ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | j+1 => later m j ∪ zeroBand m (stage (j+1)-1) (j+10)

def answered (m : ℕ) := (range (2^(m-1))).filter (pass m)
def waiting (m : ℕ) := (range (2^(m-1))).filter fun t => ¬pass m t

theorem slack (late : 28 ≤ m) (early : n ≤ levels m) : n+10 ≤ m := by
  rcases n with _|j
  · omega
  have room := selected late (show j < levels m from early)
  omega

theorem later_card (late : 28 ≤ m) (early : n ≤ levels m) :
    (later m n).card+2^(m-n-10) ≤ 2^(m-10) := by
  induction n with
  | zero => simp [later]
  | succ n ih =>
    have prev := ih (by omega)
    have dep := slack late early
    obtain ⟨pos,room⟩ := selected late (show n < levels m from early)
    have cost := zero_size pos room
    have sum := (card_union_le (later m n) (zeroBand m (stage (n+1)-1) (n+10))).trans
      (Nat.add_le_add_left cost _)
    rw [later]
    rw [show m-(n+10)-1=m-(n+1)-10 by omega] at sum
    rw [show m-n-10=m-(n+1)-10+1 by omega,pow_succ] at prev
    omega

theorem later_cover {j : ℕ} (early : j<n)
    (mem : t ∈ zeroBand m (stage (j+1)-1) (j+10)) : t ∈ later m n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [later]
    by_cases smaller : j<n
    · exact mem_union_left _ (ih smaller)
    rw [show n=j by omega]
    exact mem_union_right _ mem

theorem unlit_count (late : 28 ≤ m) :
    (waiting m).card+2^(m-levels m-10) ≤ 5*2^(m-10) := by
  have sub : waiting m ⊆ zeroBand m 6 7 ∪ later m (levels m) := by
    intro t mem
    obtain ⟨lo,no⟩ := mem_filter.mp mem
    have keep : hold m t := by by_contra bad;exact no ((pass_iff late t).mpr bad)
    rcases keep with first|⟨j,early,test⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨lo,first⟩)
    exact mem_union_right _ (later_cover early (mem_filter.mpr ⟨lo,test⟩))
  have bound := (card_le_card sub).trans (card_union_le _ _)
  have first := zero_size (by decide : 1 ≤ 6) (by omega : 6+7 ≤ m)
  rw [show m-7-1=m-10+2 by omega,pow_add] at first
  have last := later_card late le_rfl
  omega

theorem count_all (m : ℕ) : (answered m).card+(waiting m).card=2^(m-1) := by
  rw [answered,waiting,card_filter_add_card_filter_not,card_range]

/-- Over 507 of every 512, using only the indicated windows. -/
theorem share (late : 28 ≤ m) :
    507*2^(m-1) < 512*(answered m).card := by
  have div : 2^(m-1)=512*2^(m-10) := by
    rw [show (512:ℕ)=2^9 by decide,← pow_add,show 9+(m-10)=m-1 by omega]
  have missed := unlit_count late
  have pos := Nat.two_pow_pos (m-levels m-10)
  have total := count_all m
  omega

theorem counted_full (late : 28 ≤ m) (mem : t ∈ answered m) :
    t ∈ Icc 1 (2^(m-1)) ∧ Full m t := by
  obtain ⟨range,ok⟩ := mem_filter.mp mem
  have top := (mem_range.mp range).le
  have live : t≠0 := by
    rintro rfl
    exact ((pass_iff late 0).mp ok) (Or.inl (by simp [zeros]))
  exact ⟨mem_Icc.mpr ⟨by omega,top⟩,pass_full late top ok⟩

theorem initial_share (late : 28 ≤ m) (below : m < 128) :
    127*2^(m-1) ≤ 128*(answered m).card := by
  have cut := unlit_count late
  rw [first_only below,Nat.sub_zero] at cut
  have total := count_all m
  have div : 2^(m-1)=512*2^(m-10) := by
    rw [show (512:ℕ)=2^9 by decide,← pow_add,show 9+(m-10)=m-1 by omega]
  omega

end Stripes.Group3
