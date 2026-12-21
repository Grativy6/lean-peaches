import ThinCell

/- Compare the ordinary assignment, where all t−1 histories are
   represented, to one with exactly two positive histories.
   Only the two displayed clock distributions are fixed here.
   A requirement to keep every earlier prefix will be stronger. -/
noncomputable section
namespace TwoHolds
open GapWord Hidden Finset TwoEnds TwoPaths ThinCell Concentrate
variable {N : ℕ} {w : Pattern.Rates} {μ : Tree}

theorem one_per_history (a : TwoEnds.present w (N+3) (capacity (N+3)))
    {p : Word} (v : p∈group N) : copies N (weight w) p=1 := by
  have g := ((Masks.member _ _ _ _).mp v).1
  rw [copies,weight,List.length_cons,last,g,PaceMass.final_unit a]

theorem all (a : TwoEnds.present w (N+3) (capacity (N+3))) :
    (supported N (weight w)).card=N+2 := by
  rw [supported,filter_true_of_mem (fun p h => by rw [one_per_history a h];norm_num)]
  exact size _

theorem exhaust (h : Shows μ w)
    (a : TwoEnds.present w (N+3) (capacity (N+3))) (A : Finset Word)
    (sub : A⊆group N) (positive : ∀ p∈A, 0<copies N μ p)
    (t : ∑ p∈A, copies N μ p=(N:ℝ)+2) : supported N μ=A := by
  ext p
  rw [supported,mem_filter]
  refine ⟨?_,fun g => ⟨sub g,positive p g⟩⟩
  rintro ⟨l,z⟩
  by_contra v
  have s := sum_le_sum_of_subset_of_nonneg (insert_subset l sub)
    (f:=copies N μ) (fun i _ _ => mul_nonneg (Nat.cast_nonneg _) (h.nonneg _))
  rw [sum_insert v,t,total h a] at s
  linarith

theorem sharp (a : TwoEnds.present w (N+3) (capacity (N+3))) :
    ∃ μ, Shows μ w ∧ Hidden.counted μ (N+4) (capacity (N+3)) ∧
      supported N μ={first N,recent N} ∧ (supported N μ).card=2 ∧
      copies N μ (first N)=(N:ℝ)+1 ∧ copies N μ (recent N)=1 := by
  let u := Concentrate.design N w
  have h : Shows u w := all_clocks a
  have g : copies N u (first N)=(N:ℝ)+1 :=
    (final a _ (width N).1).trans (Whole.active le_rfl)
  have r := recent_fixed h a
  have eq : supported N u={first N,recent N} := by
    apply exhaust h a _ (insert_subset (first_mem _) (singleton_subset_iff.mpr (recent_mem _)))
    · intro p l
      rw [mem_insert,mem_singleton] at l
      rcases l with rfl|rfl
      · rw [g];positivity
      rw [r];norm_num
    rw [sum_pair (apart _ _),g,r]
    ring
  exact ⟨u,h,all_units _ a.2.1,eq,by rw [eq,card_pair (apart _ _)],g,r⟩

theorem seventeen (a : TwoEnds.present w 18 262145) :
    (supported 15 (weight w)).card=17 ∧
    (∀ μ, Shows μ w → 2≤(supported 15 μ).card) ∧
    ∃ μ, Shows μ w ∧ counted μ 19 262145 ∧ (supported 15 μ).card=2 ∧
      copies 15 μ (first 15)=16 ∧ copies 15 μ (recent 15)=1 := by
  obtain ⟨u,h,z,_,m,r,f⟩ := sharp (N:=15) a
  exact ⟨all (N:=15) a,fun _ k => lower k a,u,h,z,m,by norm_num at r;exact r,f⟩

end TwoHolds
