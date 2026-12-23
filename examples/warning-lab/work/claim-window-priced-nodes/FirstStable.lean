import LastOverlap
noncomputable section
namespace Window.Addresses
open Window.OddSurvey Finset Polynomial Window.K Window.Warning Window.Block Window.High

variable {s : Finset ℕ} {F : R[X]} {i n B base : ℕ} {d : ℕ → ℕ}

theorem Record.center (h : Record F s d) (hi : i∈s) (B : ℕ) :
    address F s d i B ≡ i [MOD 2^(d i)] :=
  (h.walk_ok hi _).1

theorem Record.whole (h : Record F s d) (pos : s.Nonempty)
    (pay : ∀ i∈s, rent s i≤B) (live : Passes F B n) :
    ∃ i∈s, answer F s d B i n := by
  let c := fun i => min (d i) (lengths s B i)
  have fund : Funded F s c := fun j hj =>
    dvd_trans (pow_dvd_pow _ (Nat.add_le_add_left (min_le_left (d j) (lengths s B j)) _))
      (h.pay j hj)
  have enough : ∀ j∈s, rent s j+c j≤B := by
    intro j hj
    have := pay j hj
    unfold c lengths;omega
  obtain ⟨a,ha,same⟩ := variable_cover h.mono h.deg pos fund enough live
  refine ⟨a,ha,?_⟩
  rcases le_total (d a) (lengths s B a) with l|l
  · rw [show c a=d a from min_eq_left l] at same
    have b := pay a ha
    exact (h.within ha (by unfold lengths at l;omega) same).mp live
  · rw [show c a=lengths s B a from min_eq_right l] at same
    exact same.trans ((h.center ha B).symm.of_dvd (Nat.pow_dvd_pow _ l))

theorem Record.before (h : Record F s (radius s)) (pos : s.Nonempty)
    (floor : ∀ i∈s, base≤rent s i) (le : base≤B) (early : B<threshold s) :
    (matchesAt F (B-base) B).card < volume s base := by
  classical
  by_cases pay : ∀ i ∈ s, rent s i≤B
  · let addr := fun i => address F s (radius s) i B
    let C := fun i => cylinder (B-base) (lengths s B i) (addr i)
    have part : matchesAt F (B-base) B ⊆ s.biUnion C := by
      intro n hn
      obtain ⟨size,test⟩ := is_match.mp hn
      obtain ⟨a,ha,w⟩ := h.whole pos pay test
      exact mem_biUnion.mpr ⟨a,ha,in_cell.mpr ⟨size,w⟩⟩
    obtain ⟨i,hi,j,hj,both⟩ := double_booked pos early floor addr
      (fun _ ha => h.center ha B)
    exact (card_le_card part).trans_lt
      ((strictly_fewer C hi hj both).trans_eq (sum_cells base floor pay addr))
  · push Not at pay
    obtain ⟨i,hi,gt⟩ := pay
    have lo : (matchesAt F (B-base) B).card ≤ 2^(B-base) :=
      (card_le_card (filter_subset _ _)).trans_eq (card_range _)
    have v : (2:ℕ)^(rent s i-base) ≤ volume s base :=
      Finset.single_le_sum (f:=fun j => (2:ℕ)^(rent s j-base)) (fun _ _ => Nat.zero_le _) hi
    exact lo.trans_lt ((Nat.pow_lt_pow_right (by decide) (by omega)).trans_le v)

theorem Record.first (h : Record F s (radius s)) (pos : s.Nonempty)
    (floor : ∀ i∈s, base≤rent s i) (le : base≤B) :
    (matchesAt F (B-base) B).card = volume s base ↔ threshold s≤B := by
  constructor
  · exact fun eq => by_contra fun low =>
      (h.before pos floor le (lt_of_not_ge low)).ne eq
  · exact fun high => h.size pos (fun _ hi => (to_top hi).trans high) base floor

theorem local_of_common (mono : F.Monic) (deg : F.natDegree=s.card)
    (initial : ∀ i∈s, Passes F (threshold s) i) : Record F s (radius s) :=
  ⟨mono,deg,fun _ hi => dvd_trans (pow_dvd_pow _ (to_top hi)) (initial _ hi),fun _ _ => le_rfl⟩

end Window.Addresses
