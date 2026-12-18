import Chorus
import HistorySimplex
import Mathlib.Data.Finset.Powerset

/- Two questions for the same private state. We use only hypothetical
approvals. There is no public query oracle. -/
namespace Chorus.Geometry
open Chair Finset Module
open HistorySimplex (Space profile profile_answer profile_gaps)
noncomputable section
variable {n k : ℕ}

theorem pascal_standard (n k : ℕ) : choose n k = n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => rw [choose, Nat.choose_succ_succ, ih, ih]

theorem price (n k b : ℕ) :
    Restores n (exactCount k) (2^b) ↔ n.choose k ≤ 2^b := by
  rw [known_price,pascal_standard]

abbrev Crew (n k : ℕ) := ↥((univ : Finset (Fin n)).powersetCard k)

theorem crew_card (n k : ℕ) : Fintype.card (Crew n k) = n.choose k := by
  rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]

theorem crew_size (s : Crew n k) : #s.val = k :=
  (mem_powersetCard.mp s.property).2

def votes (s : Crew n k) : Votes n := fun i => decide (i ∉ s.val)

theorem nays_filter (v : Votes n) : nays v = #(univ.filter (fun j => v j = false)) := by
  rw [card_filter]
  induction n with
  | zero => simp [nays]
  | succ n ih =>
    rw [nays, Fin.sum_univ_succ, ih, Nat.add_comm]
    cases h : v 0 <;> rfl

theorem nays_votes (s : Crew n k) : nays (votes s) = k := by
  have h : (univ.filter (fun i => votes s i = false)) = s.val := by
    ext i; simp [votes]
  rw [nays_filter,h,crew_size]

theorem all_covered (v : Votes n) (h : nays v = k) : ∃ s : Crew n k, votes s = v := by
  rw [nays_filter] at h
  refine ⟨⟨univ.filter (fun i => v i = false),mem_powersetCard.mpr ⟨subset_univ _,h⟩⟩,?_⟩
  funext i; simp [votes]

theorem clear_iff {r : ℕ} (s : Crew n k) (t : Crew n r) :
    release (votes s) (refusals (votes t)) = true ↔ s.val ⊆ t.val := by
  rw [clears]
  simp [votes,refusals,Finset.subset_iff]

def number (n k : ℕ) : Crew n k ≃ Fin (n.choose k) := Fintype.equivFinOfCardEq (crew_card n k)

/-- One coordinate for every candidate group of exactly k approvers. -/
def answers (s : Crew n k) : Space (n.choose k) :=
  WithLp.toLp 2 (fun j => if release (votes s)
    (refusals (votes ((number n k).symm j))) then (1 : ℝ) else 0)

theorem one_hot (s : Crew n k) : answers s = profile (number n k s) := by
  ext j
  rw [profile_answer]
  change (if release _ _ then (1 : ℝ) else 0) = _
  have eq (t : Crew n k) : s.val ⊆ t.val ↔ t = s := by
    refine ⟨fun h => Subtype.ext (eq_of_subset_of_card_le h ?_).symm,?_⟩
    · rw [crew_size,crew_size]
    · rintro rfl; exact Subset.rfl
  simp only [clear_iff,eq,Equiv.symm_apply_eq]

theorem same_distance : HistorySimplex.EqualGaps (@answers n k) (Real.sqrt 2) := by
  intro s t e
  rw [one_hot,one_hot]
  exact profile_gaps _ _ _ (fun h => e ((number _ _).injective h))

/-- Chat Hearthline's theorem applied to actual k-at-a-time answer vectors. -/
theorem joint_price (n k b d : ℕ) :
    HistorySimplex.Handoff (@answers n k) b d ↔ n.choose k ≤ min (2^b) (d+1) := by
  rw [HistorySimplex.handoff_iff (Real.sqrt_pos_of_pos (by norm_num)) same_distance,
    crew_card]

/-- A coordinate is 1 when the hold *survives* unanimous approval by
everyone except that seat. The hypothetical test reads its private bit. -/
def survivor (s : Crew n k) : Space n := ∑ i ∈ s.val, profile i

theorem seat (s : Crew n k) (i : Fin n) :
    survivor s i = if i ∈ s.val then 1 else 0 := by
  let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) i
  change proj (∑ j ∈ s.val, profile j) = _
  rw [map_sum]
  change (∑ j ∈ s.val, profile j i) = _
  simp only [profile_answer,sum_ite_eq]

theorem survives (s : Crew n k) (i : Fin n) :
    survivor s i = if release (votes s) (onlyNo i) then 0 else 1 := by
  rw [all_except,seat]
  by_cases h : i ∈ s.val <;> simp [votes,h]

theorem overlap (s t : Crew n k) :
    dist (survivor s) (survivor t) ^ 2 = 2 * ((k : ℝ) - (#(s.val ∩ t.val) : ℝ)) := by
  rw [EuclideanSpace.dist_sq_eq]
  have entry (i : Fin n) :
      dist (survivor s i) (survivor t i) ^ 2 =
        (if i ∈ s.val \ t.val then (1 : ℝ) else 0) +
        (if i ∈ t.val \ s.val then (1 : ℝ) else 0) := by
    rw [seat,seat]
    by_cases a : i ∈ s.val <;> by_cases b : i ∈ t.val <;>
      simp [a,b,Real.dist_eq]
  simp_rw [entry]
  rw [sum_add_distrib,sum_ite_mem,sum_ite_mem,univ_inter,univ_inter,
      sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one]
  have a := card_sdiff_add_card_inter s.val t.val
  have b := card_sdiff_add_card_inter t.val s.val
  rw [crew_size] at a
  rw [crew_size,inter_comm] at b
  have f : (#(s.val \ t.val) : ℝ) + #(s.val ∩ t.val) = k := by exact_mod_cast a
  have g : (#(t.val \ s.val) : ℝ) + #(s.val ∩ t.val) = k := by exact_mod_cast b
  linarith

/-- Swapping one seat at a time generates the same difference space as
the single-person simplex, for every nonempty proper layer. -/
theorem same_span (nonempty : 0 < k) (proper : k < n) :
    vectorSpan ℝ (Set.range (@survivor n k)) = vectorSpan ℝ (Set.range (@profile n)) := by
  apply le_antisymm
  · let base : Fin n := ⟨0,by omega⟩
    have centered (s : Crew n k) : survivor s - k • profile base ∈
        vectorSpan ℝ (Set.range (@profile n)) := by
      have mem : ∑ i ∈ s.val, (profile i - profile base) ∈
          vectorSpan ℝ (Set.range (@profile n)) := by
        apply Submodule.sum_mem
        intro i _
        exact vsub_mem_vectorSpan ℝ (Set.mem_range_self i) (Set.mem_range_self base)
      rw [sum_sub_distrib,sum_const,crew_size] at mem
      exact mem
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨s,rfl⟩,_,⟨t,rfl⟩,rfl⟩
    change survivor s - survivor t ∈ vectorSpan ℝ (Set.range (@profile n))
    have d := Submodule.sub_mem _ (centered s) (centered t)
    rw [sub_sub_sub_cancel_right] at d
    exact d
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    change profile i - profile j ∈ vectorSpan ℝ (Set.range (@survivor n k))
    by_cases ij : i = j
    · rw [ij, sub_self]; exact Submodule.zero_mem _
    have room : k-1 ≤ #((univ : Finset (Fin n)) \ {i,j}) := by
      rw [card_sdiff_of_subset (subset_univ _), card_pair ij,card_univ,Fintype.card_fin]
      omega
    obtain ⟨u,h⟩ := powersetCard_nonempty.mpr room
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
    have a : i ∉ u := fun hi => (mem_sdiff.mp (sub hi)).2 (by simp)
    have b : j ∉ u := fun hj => (mem_sdiff.mp (sub hj)).2 (by simp)
    let plus (x : Fin n) (m : x ∉ u) : Crew n k := ⟨insert x u,mem_powersetCard.mpr
      ⟨subset_univ _,by rw [card_insert_of_notMem m,sz]; omega⟩⟩
    have expand (x : Fin n) (m : x ∉ u) :
        survivor (plus x m) = profile x + ∑ l ∈ u, profile l := sum_insert m
    have delta : survivor (plus i a) -ᵥ survivor (plus j b) ∈
        vectorSpan ℝ (Set.range (@survivor n k)) :=
      vsub_mem_vectorSpan ℝ (Set.mem_range_self _) (Set.mem_range_self _)
    rwa [vsub_eq_sub,expand,expand,add_sub_add_right_eq_sub] at delta

theorem dimension (nonempty : 0 < k) (proper : k < n) :
    finrank ℝ (vectorSpan ℝ (Set.range (@survivor n k))) = n-1 := by
  rw [same_span nonempty proper]
  apply (HistorySimplex.independent (Real.sqrt_pos_of_pos (by norm_num))
    (profile_gaps n)).finrank_vectorSpan
  rw [Fintype.card_fin]
  omega

/-- Extend a set while staying inside a specified room. -/
theorem extend_in {r : ℕ} {a space : Finset (Fin n)} (sub : a ⊆ space)
    (lo : #a ≤ r) (hi : r ≤ #space) :
    ∃ b : Finset (Fin n), a ⊆ b ∧ b ⊆ space ∧ #b = r := by
  obtain ⟨u,h⟩ := powersetCard_nonempty.mpr
    (show r - #a ≤ #(space \ a) by rw [card_sdiff_of_subset sub]; omega)
  obtain ⟨part,sz⟩ := mem_powersetCard.mp h
  have sep : Disjoint a u := disjoint_left.mpr (fun _ ha hu => (mem_sdiff.mp (part hu)).2 ha)
  refine ⟨a ∪ u,subset_union_left,union_subset sub (fun i hi => (mem_sdiff.mp (part hi)).1),?_⟩
  rw [card_union_of_disjoint sep,sz]; omega

/-- Every smaller No set really is reachable by withdrawals from some k-set. -/
theorem reachable (v : Votes n) (limit : k ≤ n) :
    (∃ (s : Crew n k) (y : Votes n), revise (votes s) (approvals y) = v) ↔ nays v ≤ k := by
  constructor
  · rintro ⟨s,y,rfl⟩
    exact (yes_only _ _).trans_eq (nays_votes s)
  · intro small
    rw [nays_filter] at small
    obtain ⟨u,inc,sub,sz⟩ := extend_in (subset_univ _) small (by simpa using limit)
    refine ⟨⟨u,mem_powersetCard.mpr ⟨sub,sz⟩⟩,v,?_⟩
    funext i
    cases h : v i with
    | true => simp [revise,approvals,h]
    | false =>
      have hi : i ∈ u := inc (by simp [h])
      simp [revise,approvals,votes,h,hi]

variable {r : ℕ}

/-- At any size k ≤ r < n, the intersection of all groups that clear the
hold is exactly the set of current Nos. -/
theorem recover (lo : k ≤ r) (hi : r < n) (s : Crew n k) (i : Fin n) :
    i ∈ s.val ↔ ∀ t : Crew n r,
      release (votes s) (refusals (votes t)) = true → i ∈ t.val := by
  constructor
  · intro h t yes
    exact (clear_iff s t).mp yes h
  · intro h
    by_contra absent
    have part : s.val ⊆ univ.erase i := fun j hj => mem_erase.mpr
      ⟨fun eq => absent (eq ▸ hj),mem_univ _⟩
    obtain ⟨u,inc,sub,sz⟩ := extend_in (r := r) part (by rwa [crew_size])
      (by simp; omega)
    let t : Crew n r := ⟨u,mem_powersetCard.mpr ⟨subset_univ _,sz⟩⟩
    exact (mem_erase.mp (sub (h t ((clear_iff s t).mpr inc)))).1 rfl

/-- A single round with r authenticated Yes decisions. -/
def OneRound (n k r b : ℕ) : Prop :=
  ∃ (write : Crew n k → Fin (2^b)) (ask : Fin (2^b) → Crew n r → Bool),
    ∀ s t, ask (write s) t = release (votes s) (refusals (votes t))

theorem round_price (lo : k ≤ r) (hi : r < n) (b : ℕ) :
    OneRound n k r b ↔ n.choose k ≤ 2^b := by
  constructor
  · rintro ⟨w,f,h⟩
    have inj : Function.Injective w := by
      intro s u same
      apply Subtype.ext
      ext i
      rw [recover lo hi s i,recover lo hi u i]
      simp only [← h,same]
    simpa only [crew_card,Fintype.card_fin] using Fintype.card_le_of_injective w inj
  · intro le
    let w := fun s : Crew n k => Fin.castLE le (number n k s)
    refine ⟨w,fun j t => if h : j.val < n.choose k then
        release (votes ((number n k).symm ⟨j.val,h⟩)) (refusals (votes t))
        else false,?_⟩
    intro s t
    simp [w]

theorem outside (b : ℕ) (h : r < k ∨ n ≤ r) : OneRound n k r b := by
  refine ⟨fun _ => ⟨0,by positivity⟩,fun _ _ => decide (n ≤ r),?_⟩
  intro s t
  have bound : k ≤ n := (nays_votes s).symm.le.trans (nays_le _)
  rcases h with small | full
  · rw [too_few,decide_eq_false (by omega : ¬ n ≤ r)]
    rw [size,double_flip,nays_votes,nays_votes]
    exact small
  · have all : t.val = univ := eq_of_subset_of_card_le (subset_univ _)
      (by rw [crew_size,card_univ,Fintype.card_fin]; exact full)
    rw [decide_eq_true full,eq_comm,clear_iff,all]
    exact subset_univ _

/-- Count by choosing the n-r seats omitted from a clearing group. -/
theorem supersets (a : Finset (Fin n)) (hr : r ≤ n) :
    #(univ.filter fun u : Crew n r => a ⊆ u.val) = (n - #a).choose (n-r) := by
  let room := (univ : Finset (Fin n)) \ a
  have rm : #room = n - #a := by
    rw [show room = univ \ a from rfl,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin]
  rw [← rm,← card_powersetCard]
  have back (s : Finset (Fin n)) : univ \ (univ \ s) = s := by ext i; simp
  apply card_bij (fun u _ => univ \ u.val)
  · intro u hu
    have sub := (mem_filter.mp hu).2
    apply mem_powersetCard.mpr
    constructor
    · intro i hi
      exact mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_sdiff.mp hi).2 (sub h)⟩
    · rw [card_sdiff_of_subset (subset_univ _),crew_size,card_univ,Fintype.card_fin]
  · intro x _ y _ eq
    have same := congrArg (fun b => univ \ b) eq
    change univ \ (univ \ x.val) = univ \ (univ \ y.val) at same
    rw [back,back] at same
    exact Subtype.ext same
  · intro b hb
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hb
    have num : #(univ \ b) = r := by
      rw [card_sdiff_of_subset (subset_univ _),sz,card_univ,Fintype.card_fin]; omega
    let u : Crew n r := ⟨univ \ b,mem_powersetCard.mpr ⟨subset_univ _,num⟩⟩
    refine ⟨u,mem_filter.mpr ⟨mem_univ _,?_⟩,back b⟩
    intro i hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_sdiff.mp (sub h)).2 hi⟩

/-- All answers for one fixed size r. -/
def survey (r : ℕ) (s : Crew n k) : EuclideanSpace ℝ (Crew n r) :=
  WithLp.toLp 2 (fun t => if release (votes s) (refusals (votes t)) then (1 : ℝ) else 0)

theorem survey_sq (s t : Crew n k) (hr : r ≤ n) :
    dist (survey r s) (survey r t) ^ 2 =
      2 * (((n-k).choose (n-r) : ℝ) - ((n - #(s.val ∪ t.val)).choose (n-r) : ℝ)) := by
  have entry (u : Crew n r) :
      dist (survey r s u) (survey r t u) ^ 2 =
        (if s.val ⊆ u.val then (1 : ℝ) else 0) +
        (if t.val ⊆ u.val then (1 : ℝ) else 0) -
        2 * (if s.val ∪ t.val ⊆ u.val then (1 : ℝ) else 0) := by
    simp only [survey,WithLp.ofLp_toLp,clear_iff,union_subset_iff]
    by_cases hs : s.val ⊆ u.val <;> by_cases ht : t.val ⊆ u.val <;>
      norm_num [hs,ht,Real.dist_eq]
  rw [EuclideanSpace.dist_sq_eq]
  simp_rw [entry]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum, sum_boole,sum_boole,sum_boole,
    supersets _ hr,supersets _ hr,supersets _ hr,crew_size,crew_size]
  ring

theorem four_chairs :
    Restores 4 (exactCount 2) (2^3) ∧ ¬ Restores 4 (exactCount 2) (2^2) ∧
    HistorySimplex.Handoff (@answers 4 2) 3 5 ∧ ¬ HistorySimplex.Handoff (@answers 4 2) 3 4 ∧
    finrank ℝ (vectorSpan ℝ (Set.range (@survivor 4 2))) = 3 := by
  rw [price,price,joint_price,joint_price,dimension (by decide) (by decide)]
  decide

theorem seventeen_chairs :
    (HistorySimplex.Handoff (@answers 17 2) 8 135 ∧
      ¬ HistorySimplex.Handoff (@answers 17 2) 8 134) ∧
    (HistorySimplex.Handoff (@answers 17 8) 15 24309 ∧
      ¬ HistorySimplex.Handoff (@answers 17 8) 15 24308) ∧
    finrank ℝ (vectorSpan ℝ (Set.range (@survivor 17 8))) = 16 := by
  simp only [joint_price,dimension (by decide : 0 < 8) (by decide : 8 < 17)]
  norm_num [Nat.choose]

end
end Chorus.Geometry
