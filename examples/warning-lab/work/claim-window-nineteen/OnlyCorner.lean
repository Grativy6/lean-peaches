import Stop19

namespace Window.Nineteen
open Window.Growing Finset

/-- An observation at two initial digits plus d extra ones.
    Both a permanently matching extension and a future failure are possible. -/
def Open (d b : ℕ) : Prop :=
  (∃ x, x ≡ b [MOD period d] ∧ stop x=none) ∧
  (∃ y, y ≡ b [MOD period d] ∧ stop y≠none)

theorem away (d b : ℕ) (diff : ¬b ≡ corner d [MOD period d]) :
    stop b=none ↔ Pass d b := by
  rw [all_digits]
  refine ⟨fun all => all _,?_⟩
  intro a j
  obtain ⟨n,m⟩ := (settled (Nat.le_add_right d j) diff (Nat.ModEq.refl _)).mpr a
  exact ⟨n,m.of_dvd (pow_dvd_pow 19 (by omega))⟩

theorem child_under (d i : ℕ) : child d i ≡ corner d [MOD period d] :=
  Nat.add_mul_mod_self_left _ _ _

theorem fail_child (d : ℕ) : ∃ i<19, ¬Pass (d+1) (child d i) := by
  by_contra! a
  have h : group 19 (fun i => Pass (d+1) (child d i))=range 19 := by
    ext i
    rw [item,mem_range]
    exact and_iff_left_of_imp (a i)
  have c := children d
  rw [tally,h,card_range] at c
  split at c <;> omega

theorem new_hit (d : ℕ) (even : d%2=0) :
    ∃ i<19, Pass (d+1) (child d i) ∧ i≠next d := by
  by_contra! h
  have upper : (group 19 (fun i => Pass (d+1) (child d i))).card≤1 := by
    apply card_le_one.mpr
    intro a e b f
    obtain ⟨l,r⟩ := item.mp e
    obtain ⟨u,v⟩ := item.mp f
    exact (h a l r).trans (h b u v).symm
  have c := children d
  rw [tally,ite_eq_left even] at c
  omega

theorem next_period (d : ℕ) : period (d+1)=period d*19 := by
  rw [period,period,pow_succ _ (d+1),mul_assoc]

theorem child_unique {d i j : ℕ} (a : i<19) (b : j<19)
    (same : child d i ≡ child d j [MOD period (d+1)]) : i=j := by
  rw [child,child,next_period] at same
  exact (Nat.ModEq.mul_left_cancel' (positive d).ne'
    (Nat.ModEq.add_left_cancel' _ same)).eq_of_lt_of_lt a b

theorem permanent_child (d : ℕ) (even : d%2=0) :
    ∃ x, x ≡ corner d [MOD period d] ∧ stop x=none := by
  obtain ⟨i,l,ok,out⟩ := new_hit d even
  refine ⟨_,child_under d i,(away _ _ ?_).mpr ok⟩
  rw [next_corner]
  exact fun same => out (child_unique l (next_small d) same)

theorem permanent_descendant (d : ℕ) :
    ∃ x, x ≡ corner d [MOD period d] ∧ stop x=none := by
  by_cases e : d%2=0
  · exact permanent_child d e
  obtain ⟨x,s,p⟩ := permanent_child (d+1) (by omega)
  have dv : period d ∣ period (d+1) := by rw [next_period];exact dvd_mul_right _ _
  exact ⟨_,(s.of_dvd dv).trans (corner_lower (Nat.le_succ d)),p⟩

theorem only_corner (d b : ℕ) : Open d b ↔ b ≡ corner d [MOD period d] := by
  constructor
  · rintro ⟨⟨x,e,a⟩,y,g,h⟩
    by_contra out
    have bpass := (pass_same e).mp ((all_digits x).mp a (d+2))
    exact h ((away d y (fun m => out (g.symm.trans m))).mpr ((pass_same g).mpr bpass))
  · intro matchB
    obtain ⟨x,m,g⟩ := permanent_descendant d
    obtain ⟨i,_,f⟩ := fail_child d
    exact ⟨⟨x,m.trans matchB.symm,g⟩,_,(child_under d i).trans matchB.symm,
      fun ok => f ((all_digits _).mp ok _)⟩

theorem unique_open (d : ℕ) : ∃! b, b<period d ∧ Open d b :=
  ⟨_,⟨corner_small _,(only_corner _ _).mpr (Nat.ModEq.refl _)⟩,
    fun _ h => ((only_corner _ _).mp h.2).eq_of_lt_of_lt h.1 (corner_small d)⟩

end Window.Nineteen
