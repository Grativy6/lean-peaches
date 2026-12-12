import clients.ColorRank

/-! Compare moments of any signed edge sum with those of the
complete ordered square, loops included. Each monomial averages
to zero or one over the sign cube. -/
namespace CleanPeaches.SignMoments
open Finset ParityGraph

def Character (w : Finset ℕ → ℤ) : Prop := w ∅ = 1 ∧ ∀ d : ℕ,
  (∀ S, w (flip d S) = w S) ∨ (∀ S, w (flip d S) = -w S)

theorem multiply {w v : Finset ℕ → ℤ} (a : Character w) (b : Character v) :
    Character (fun S ↦ w S * v S) := by
  refine ⟨by simp only [a.1,b.1,one_mul],fun d ↦ ?_⟩
  rcases a.2 d with h|h <;> rcases b.2 d with k|k
  · exact Or.inl fun S ↦ by simp only [h,k]
  · exact Or.inr fun S ↦ by simp only [h,k,mul_neg]
  · exact Or.inr fun S ↦ by simp only [h,k,neg_mul]
  · exact Or.inl fun S ↦ by simp only [h,k,neg_mul_neg]

theorem single (i : ℕ) : Character (fun S ↦ sign S i) := by
  refine ⟨by simp [sign],fun d ↦ ?_⟩
  by_cases h : i=d
  · exact Or.inr fun S ↦ by simp only [flipped,ite_eq_left h]
  · exact Or.inl fun S ↦ by simp only [flipped,ite_eq_right h]

theorem edge (e : Edge) : Character (fun S ↦ product S e) :=
  multiply (single e.1) (single e.2)

theorem permute {H d : ℕ} (mem : d ∈ labels H) (F : Finset ℕ → ℤ) :
    ∑ S ∈ colors H, F (flip d S) = ∑ S ∈ colors H, F S :=
  sum_nbij' (flip d) (flip d) (fun _ ↦ flip_keeps mem) (fun _ ↦ flip_keeps mem)
    (fun S _ ↦ flip_flip d S) (fun S _ ↦ flip_flip d S) (fun _ _ ↦ rfl)

theorem positive {w : Finset ℕ → ℤ} (ch : Character w) (H : ℕ) :
    0 ≤ ∑ S ∈ colors H, w S := by
  by_cases fixed : ∀ d ∈ labels H, ∀ S, w (flip d S) = w S
  · have eq (S : Finset ℕ) (h : S ⊆ labels H) : w S = 1 := by
      induction S using Finset.induction_on with
      | empty => exact ch.1
      | insert i S outside ih =>
        have e : flip i S = insert i S := by
          ext j
          by_cases same : j=i <;> simp [ParityGraph.flip,mem_symmDiff,same,outside]
        obtain ⟨hi,hs⟩ := insert_subset_iff.mp h
        rw [← e,fixed i hi,ih hs]
    exact sum_nonneg fun S h ↦ zero_le_one.trans_eq (eq S (mem_powerset.mp h)).symm
  push Not at fixed
  obtain ⟨d,hd,s,bad⟩ := fixed
  have neg := (ch.2 d).resolve_left (fun h ↦ bad (h s))
  have h := permute hd w
  simp only [neg,sum_neg_distrib] at h
  omega

def moment (H : ℕ) (G : Finset Edge) (w : Finset ℕ → ℤ) (k : ℕ) :=
  ∑ S ∈ colors H, w S * imbalance G S ^ k

theorem step (H : ℕ) (G : Finset Edge) (w : Finset ℕ → ℤ) (k : ℕ) :
    moment H G w (k+1) = ∑ e ∈ G, moment H G (fun S ↦ w S * product S e) k := by
  rw [moment]
  simp only [moment]
  rw [sum_comm (s:=G)]
  apply sum_congr rfl
  intro S _
  rw [←sum_mul,←mul_sum,← imbalance,pow_succ]
  ring

theorem nonneg (H : ℕ) (G : Finset Edge) (k : ℕ)
    {w : Finset ℕ → ℤ} (ch : Character w) : 0 ≤ moment H G w k := by
  induction k generalizing w with
  | zero => simpa [moment] using positive ch H
  | succ k ih =>
    rw [step]
    exact sum_nonneg fun e _ ↦ ih (multiply ch (edge e))

theorem mono {G D : Finset Edge} (sub : G ⊆ D) (H k : ℕ)
    {w : Finset ℕ → ℤ} (ch : Character w) : moment H G w k ≤ moment H D w k := by
  induction k generalizing w with
  | zero => simp [moment]
  | succ k ih =>
    rw [step,step]
    apply (sum_le_sum (fun e _ ↦ ih (multiply ch (edge e)))).trans
    exact sum_le_sum_of_subset_of_nonneg sub fun e _ _ ↦ nonneg _ _ _ (multiply ch (edge e))

def total (H : ℕ) (S : Finset ℕ) := ∑ d ∈ labels H, sign S d

theorem complete (H : ℕ) (S : Finset ℕ) :
    imbalance ((labels H) ×ˢ (labels H)) S = total H S ^ 2 := by
  rw [imbalance,total,sq,sum_product,sum_mul_sum]
  rfl

theorem dominate (H n k : ℕ) :
    (∑ S ∈ colors H, imbalance (edges H n) S ^ k) ≤ ∑ S ∈ colors H, total H S ^ (2*k) := by
  have h := mono (G:=edges H n) (filter_subset _ _) H k
    (show Character (fun _ ↦ 1) from ⟨rfl,fun _ ↦ Or.inl fun _ ↦ rfl⟩)
  simpa only [moment,one_mul,complete,pow_mul] using h

end CleanPeaches.SignMoments
