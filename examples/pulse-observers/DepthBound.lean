import Execute

noncomputable section
namespace DepthBound
open Required ProbeTree Five

theorem sorted :
    sample A ≤ sample B ∧ sample B ≤ sample C ∧ sample C ≤ sample D ∧ sample D ≤ sample E := by
  have aux {a b c d e : ℝ} (w : region A a) (x : region B b)
      (y : region C c) (z : region D d) (t : region E e) :
      a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d ≤ e := by
    simp only [region] at w x y z t
    exact ⟨by linarith [w.2,x.1],by linarith [x.2,y.1],by linarith [y.2,z.1],
      by linarith [z.2,t.1]⟩
  exact aux (sample_region A) (sample_region B) (sample_region C)
    (sample_region D) (sample_region E)

theorem one_change (p : Test) : count (shape (fun i => bit p (sample i))) ≤ 1 := by
  have aux (a b c d e : Bool)
      (u : a = true → b = true) (v : b = true → c = true)
      (w : c = true → d = true) (z : d = true → e = true) :
      (decide (a ≠ b)).toNat + (decide (b ≠ c)).toNat +
      (decide (c ≠ d)).toNat + (decide (d ≠ e)).toNat ≤ 1 := by
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp_all
  obtain ⟨h,k,l,r⟩ := sorted
  exact aux _ _ _ _ _ (PublicTrail.sorted p h) (PublicTrail.sorted p k)
    (PublicTrail.sorted p l) (PublicTrail.sorted p r)

def separate {α : Type} [DecidableEq α] (f : Cell → α) (i j : Cell) :=
  (decide (f i ≠ f j)).toNat

theorem subadd (f : Cell → Bool) (g : Cell → List Bool) (i j : Cell) :
    separate (fun c => f c :: g c) i j ≤ separate f i j + separate g i j := by
  unfold separate
  by_cases h : f i = f j <;> by_cases a : g i = g j <;> simp [h,a]

def flat (ps : List Test) := fun i => FixedList.bits ps (sample i)

theorem length_bound (ps : List Test) : count (shape (flat ps)) ≤ ps.length := by
  induction ps with
  | nil => simp [shape,count,flat,FixedList.bits]
  | cons p ps ih =>
    let f := fun i => bit p (sample i)
    have aux : count (shape (flat (p::ps))) ≤ count (shape f) + count (shape (flat ps)) := by
      have eq : flat (p::ps) = fun i => f i :: flat ps i := by rfl
      rw [eq]
      have h := subadd f (flat ps) A B
      have k := subadd f (flat ps) B C
      have l := subadd f (flat ps) C D
      have m := subadd f (flat ps) D E
      simp only [count,shape]
      simp only [separate] at h k l m
      omega
    rw [List.length_cons, Nat.add_comm]
    exact aux.trans (Nat.add_le_add (one_change p) ih)

variable {α : Type}

def tests : ProbeTree.Tree α → List Test
  | .leaf _ => []
  | .ask p l r => p :: tests l ++ tests r

theorem reconstruct (t : ProbeTree.Tree α) {x y : ℝ}
    (h : ∀ p ∈ tests t, bit p x = bit p y) : trail t x = trail t y := by
  induction t with
  | leaf => rfl
  | ask p l r L R =>
    have a := h p (by simp [tests])
    have b := L (fun v hv => h v (by simp [tests,hv]))
    have c := R (fun v hv => h v (by simp [tests,hv]))
    simp [trail,ProbeTree.next,a,b,c]

theorem flattened (t : ProbeTree.Tree α) {i j : Cell} (k : history t i ≠ history t j) :
    flat (tests t) i ≠ flat (tests t) j := by
  intro eq
  apply k
  exact reconstruct t (List.map_inj_left.mp eq)

theorem nodes (t : ProbeTree.Tree α) :
    count (shape (history t)) ≤ (tests t).length := by
  have h : coarser (shape (history t)) (shape (flat (tests t))) := by
    simp only [coarser,shape,decide_eq_true_eq]
    exact ⟨flattened t,flattened t,flattened t,flattened t⟩
  exact (count_le h).trans (length_bound _)

theorem capacity (t : ProbeTree.Tree α) :
    (tests t).length + 1 ≤ 2 ^ depth t := by
  induction t with
  | leaf => simp [tests,depth]
  | ask p l r L R =>
    have a : (tests l).length + 1 ≤ 2 ^ max (depth l) (depth r) :=
      L.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have b : (tests r).length + 1 ≤ 2 ^ max (depth l) (depth r) :=
      R.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    simp only [depth,tests,List.length_cons,List.length_append,pow_succ]
    omega

theorem minimum_nodes [DecidableEq α] {t : ProbeTree.Tree α} {f : Cell → α}
    (p : certified (question f) t) :
    count (close (shape f)) ≤ (tests t).length :=
  (count_le (unavoidable p)).trans (nodes t)

theorem minimum_rounds [DecidableEq α] {t : ProbeTree.Tree α} {f : Cell → α}
    (p : certified (question f) t) :
    Planner.rounds (shape f) ≤ depth t := by
  have h := (Nat.add_le_add_right (minimum_nodes p) 1).trans (capacity t)
  unfold Planner.rounds
  dsimp only
  by_cases large : 3 ≤ depth t
  · split_ifs <;> omega
  have q : depth t = 0 ∨ depth t = 1 ∨ depth t = 2 := by omega
  rcases q with e|e|e <;> rw [e] at h ⊢ <;> norm_num at h <;> split_ifs <;> omega

theorem used (s : Planner.Plan) :
    (tests (Execute.realize s)).length = Planner.calls s := by
  induction s <;> simp_all [tests,Execute.realize,Planner.calls]

theorem optimal [DecidableEq α] (f : Cell → α) :
    certified (question f) (Execute.choose f) ∧
    ∀ t, certified (question f) t →
      depth (Execute.choose f) ≤ depth t ∧
      (tests (Execute.choose f)).length ≤ (tests t).length := by
  refine ⟨Execute.works f,fun t p => ?_⟩
  have eq {β : Type} (r : Cell → β) (s : ProbeTree.Tree Cell) :
      tests (relabel r s) = tests s := by
    induction s <;> simp_all [tests,relabel]
  rw [Execute.rounds_eq,Execute.choose,eq,used,(Planner.exact_shape _).2.1]
  exact ⟨minimum_rounds p,minimum_nodes p⟩

end DepthBound
