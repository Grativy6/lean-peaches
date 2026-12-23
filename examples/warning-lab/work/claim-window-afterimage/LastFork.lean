import MissingPair
noncomputable section
namespace Window.Spill
open Window.Addresses Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {k t b y L G C A c d M : ℕ} {tree : Tree}

def Chart (k : ℕ) (tree : Tree) (L G C A : ℕ) :=
  liveStart tree=L ∧ gone tree=G ∧ finalCount k tree 0=C ∧
    tally k (max L G-1) tree 0 0=A ∧ A≠C ∧ 1≤max L G

instance (k : ℕ) (tree : Tree) (L G C A : ℕ) : Decidable (Chart k tree L G C A) := by
  unfold Chart;infer_instance

theorem Chart.threshold (ch : Chart k tree L G C A) : start tree=max L G := by
  rw [start,ch.1,ch.2.1]

theorem Chart.first (ch : Chart k tree L G C A) (V : Valid k tree 0 0) (b : ℕ) :
    (∀ u≥b, ∀ z : ℕ, 2^b ∣ z → (states k u z).card=C) ↔ max L G≤b := by
  rw [←ch.2.2.1,←ch.threshold]
  apply first_stable V
  rw [ch.threshold,ch.2.2.2.1,ch.2.2.1]
  exact ch.2.2.2.2.1

theorem Chart.price (ch : Chart k tree L G C A) (V : Valid k tree 0 0)
    (hk : 0<k) (le : max L G≤b) (low : 2^(max L G)∣y) (bits : ℕ) :
    Cover.Given k b y bits ↔ C≤2^bits := by
  have one := ch.2.2.2.2.2
  rw [←ch.threshold] at le low one
  rw [cost_at V hk b _ _ (by omega) low,late_formula tree le,ch.2.2.1]

theorem as_rows (k b y : ℕ) : states k b y=Cover.rows k b y := by
  rw [states,Cover.rows];exact Finset.filter_congr (fun _ _ => Iff.rfl)

theorem Chart.turn (ch : Chart k tree L G C A) (V : Valid k tree 0 0)
    (e : t+1=max L G) :
    (states k t 0).card=A ∧ (states k (t+1) 0).card=C ∧
    (states k (t+1) (2^t)).card=2*A-C := by
  have prev : (states k t 0).card=A := by
    rw [table V (dvd_zero _),←ch.2.2.2.1,←e,Nat.add_sub_cancel]
  have after : (states k (t+1) 0).card=C := by
    rw [last V (dvd_zero _) (by rw [ch.threshold,←e]),ch.2.2.1]
  have both := Census.fork k t 0 (Nat.two_pow_pos t)
  rw [zero_add,←as_rows,←as_rows,←as_rows,prev,after] at both
  exact ⟨prev,after,by omega⟩

theorem slice_roof (rule : ∀ x b : ℕ, x≡c [MOD 2^d] →
    (2^b ∣ ways x k ↔ b≤t ∧ x≡c [MOD 2^half (b+M)])) (b : ℕ) :
    (slice k b 0 c d).card=
    if b≤t then space (k.log2+b) (max d (half (b+M))) c else 0 := by
  split
  · next ok =>
    rw [←capacity];congr 1
    ext n
    rw [in_cell,mem_slice,Nat.modEq_zero_iff_dvd]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨inward,paid⟩
      have next := ((rule n b inward).mp paid).2
      rcases le_total d (half (b+M)) with h|h
      · rwa [max_eq_right h]
      · rwa [max_eq_left h]
    intro q
    have r := q.of_dvd (Nat.pow_dvd_pow _ (le_max_left _ _))
    exact ⟨r,(rule _ _ r).mpr ⟨ok,q.of_dvd (Nat.pow_dvd_pow _ (le_max_right _ _))⟩⟩
  next no =>
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro n mem
    obtain ⟨_,inward,paid⟩ := mem_slice.mp mem
    exact no ((rule _ _ inward).mp (Nat.modEq_zero_iff_dvd.mp paid)).1

end Window.Spill
