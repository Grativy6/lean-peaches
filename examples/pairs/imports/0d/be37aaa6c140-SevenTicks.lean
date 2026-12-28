import ShiftError

/- Compare seven consecutive readings at fourteen changes.
   Equal lower phases cannot split into a new collision. Extend
   only the unequal pairs surviving at the previous precision. -/
namespace SevenTicks
open Window.K Window.Warning Window.Warning.Lift
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def Q (d : ℕ) := 2^(3+d)
def see (d n : ℕ) := ways n 14 % 2^d
def agree (d t u v : ℕ) := ∀ i<t, see d (u+i)=see d (v+i)
def solves (d t : ℕ) := ∀ u v, agree d t u v ↔ u%Q d=v%Q d

theorem periodic (d x y : ℕ) (e : x%Q d=y%Q d) : see d x=see d y := by
  cases d with
  | zero => simp [see,Nat.mod_one]
  | succ d =>
    have h := (trace_iff 3 14 d x y (by decide) (by decide)).mpr e
    simpa [Trace,see] using congrFun h 0

theorem upper (d t u v : ℕ) (h : u%Q d=v%Q d) : agree d t u v :=
  fun i _ => periodic _ _ _ (Nat.ModEq.add_right i h)

theorem lower (d b t u v : ℕ) (l : d ≤ b) (h : agree b t u v) : agree d t u v :=
  fun i x => Nat.ModEq.of_dvd (Nat.pow_dvd_pow 2 l) (h i x)

theorem twice (d : ℕ) : Q (d+1)=Q d*2 := by
  unfold Q
  rw [← Nat.add_assoc,pow_succ]

theorem either_half (d u : ℕ) : u%Q (d+1)=u%Q d ∨ u%Q (d+1)=u%Q d+Q d := by
  rw [twice]
  have e := Nat.mod_mul_right_mod u (Q d) 2
  have p := Nat.mod_lt u (show 0<Q d*2 by unfold Q;positivity)
  generalize u%(Q d*2)=x at e p ⊢
  by_cases l : x<Q d
  · exact Or.inl ((Nat.mod_eq_of_lt l).symm.trans e)
  · rw [Nat.mod_eq_sub_mod (by omega : Q d≤x),Nat.mod_eq_of_lt (by omega : x-Q d<Q d)] at e
    omega

theorem half_flip (d n : ℕ) :
    see (d+1) (n+Q d) = see (d+1) n ↔ ways n 6 % 2=0 := by
  have h := pulse n 14 3 d (by decide)
  change ways (n+Q d) 14%_ = (ways n 14+2^d*ways n 6)%_ at h
  unfold see
  rw [h]
  change ways n 14 + 2^d*ways n 6 ≡ ways n 14 [MOD 2^(d+1)] ↔ _
  rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
      pow_succ,Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos d),Nat.dvd_iff_mod_eq_zero]

theorem diagonal (d u v : ℕ) (H : agree (d+1) 7 u v) (e : u%Q d=v%Q d) :
    u%Q (d+1)=v%Q (d+1) := by
  have no (x y : ℕ) (s : agree (d+1) 7 x y)
      (p : x%Q (d+1)=x%Q d) (r : y%Q (d+1)=x%Q d+Q d) : False := by
    obtain ⟨i,w,h⟩ := ShiftError.odd_within x 6
    have a : (x+Q d)%Q (d+1)=y%Q (d+1) := by
      rw [← Nat.mod_add_mod,p,r,Nat.mod_eq_of_lt]
      rw [twice]
      have z := Nat.mod_lt x (show 0<Q d by unfold Q;positivity)
      omega
    have eq := upper _ 7 _ _ a i (by omega)
    rw [Nat.add_right_comm x (Q d) i] at eq
    have bad := (half_flip d (x+i)).mp (eq.trans (s i (by omega)).symm)
    omega
  rcases either_half d u with a|a <;> rcases either_half d v with b|b
  · rw [a,b,e]
  · exact False.elim (no _ _ H a (by rw [b,e]))
  · exact False.elim (no v u (fun i l => (H i l).symm) b (by rw [a,e]))
  · rw [a,b,e]

def check (d u v : ℕ) : Bool :=
  (List.range 7).all fun i =>
    (along (u+i) 14).2%2^d == (along (v+i) 14).2%2^d

def children (d : ℕ) (pair : ℕ × ℕ) :=
  let x := pair.1
  let y := pair.2
  [(x,y),(x+Q d,y),(x,y+Q d),(x+Q d,y+Q d)]

def bad : ℕ → List (ℕ × ℕ)
  | 0 => (List.range 8).flatMap fun i =>
          ((List.range 8).filter (fun j => i != j)).map (fun j => (i,j))
  | d+1 => ((bad d).flatMap (children d)).filter (fun z => check (d+1) z.1 z.2)

theorem kept (d u v : ℕ) (h : agree d 7 u v) : check d u v=true := by
  unfold check
  apply List.all_eq_true.mpr
  intro i l
  simp only [along_exact,beq_iff_eq]
  exact h i (List.mem_range.mp l)

theorem remains (d u v : ℕ) (h : agree d 7 u v) (ne : u%Q d ≠ v%Q d) :
    (u%Q d,v%Q d) ∈ bad d := by
  induction d with
  | zero =>
    rw [bad]
    exact List.mem_flatMap.mpr ⟨u%8,List.mem_range.mpr (Nat.mod_lt _ (by decide)),
      List.mem_map.mpr ⟨v%8,List.mem_filter.mpr
        ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)),bne_iff_ne.mpr ne⟩,rfl⟩⟩
  | succ d ih =>
    have e := ih (lower _ _ _ _ _ (Nat.le_succ d) h) (fun w => ne (diagonal _ _ _ h w))
    rw [bad,List.mem_filter]
    constructor
    · refine List.mem_flatMap.mpr ⟨_,e,?_⟩
      rcases either_half d u with a|a <;> rcases either_half d v with b|b <;>
        rw [a,b] <;> simp [children]
    · apply kept
      intro i p
      exact (upper (d+1) 7 (u%Q (d+1)) u (Nat.mod_mod _ _) i p).trans
        ((h i p).trans (upper (d+1) 7 (v%Q (d+1)) v (Nat.mod_mod _ _) i p).symm)

theorem empty : bad 9=[] := by decide +kernel

theorem enough (d : ℕ) (ge : 9 ≤ d) : solves d 7 := by
  intro u v
  refine ⟨?_,upper _ _ _ _⟩
  intro h
  have e : bad d=[] := by
    clear h
    induction ge with
    | refl => exact empty
    | step _ ih => simp [bad,ih]
  by_contra ne
  have m := remains d u v h ne
  simp [e] at m

theorem below (d : ℕ) (h : d≤8) : ¬solves d 7 := by
  have old : agree 8 7 7 1032 := by
    have test : ∀ i : Fin 7, (along (7+i.val) 14).2%256=(along (1032+i.val) 14).2%256 :=
      by decide +kernel
    intro i le
    have t := test ⟨i,le⟩
    rw [along_exact,along_exact] at t
    exact t
  intro hyp
  have eq := (hyp 7 1032).mp (lower _ _ _ _ _ h old)
  have d8 : 8∣Q d := Nat.pow_dvd_pow 2 (by omega : 3≤3+d)
  have t := Nat.ModEq.of_dvd d8 eq
  exact absurd t (by decide)

theorem exact_precision (d : ℕ) : solves d 7 ↔ 9 ≤ d :=
  ⟨fun h => Nat.le_of_not_gt (fun l => below _ (by omega) h),enough d⟩

theorem six (d : ℕ) : agree (d+1) 6 17 (17+Q d) := by
  have small : ∀ i : Fin 6, (along (17+i.val) 6).2%2=0 := by decide +kernel
  intro i l
  rw [Nat.add_right_comm 17]
  apply Eq.symm
  apply (half_flip d (17+i)).mpr
  have t := small ⟨i,l⟩
  rw [along_exact] at t
  exact t

theorem ticks (d t : ℕ) (p : 9≤d) : solves d t ↔ 7≤t := by
  constructor
  · intro h
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
    apply Nat.le_of_not_gt
    intro l
    have e : 17 ≡ 17+Q b [MOD Q (b+1)] := (h 17 _).mp (fun i w => six b i (by omega))
    rw [Nat.modEq_iff_dvd' (Nat.le_add_right _ _),Nat.add_sub_cancel_left,twice] at e
    have pos : 0 < Q b := Nat.two_pow_pos _
    have := Nat.le_of_dvd pos e
    omega
  · intro h u v
    exact ⟨fun e => (enough _ p u v).mp (fun i l => e i (by omega)),upper _ _ _ _⟩

end SevenTicks
