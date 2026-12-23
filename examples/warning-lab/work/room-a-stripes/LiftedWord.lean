import SixSpare

noncomputable section
namespace Stripes.Lifted
open Center Density Frequency Finset Run Seeds Reentry Moments Window.Settling

variable {A a n b x y k l z e m q i j r C D W : ℕ} {β : ℤ}

/-- D is the proposed depth and W the required input width. -/
structure Choice (A b : ℕ) (β : ℤ) (x C D W : ℕ) : Prop where
  data : WindowData A b β
  reach : A ≤ x
  same : x%2^19=b
  cost : Run.cost x A=C
  depth : D=atLevel C β
  width : W=length C β
  high : High (moment A x 1) ((W:ℤ)-2)

theorem WindowData.choose (w : WindowData A b β) :
    ∃ x C D W, Choice A b β x C D W := by
  obtain ⟨k,le,same,paid⟩ := w.obtain_input
  exact ⟨k,_,_,_,w,le,same,rfl,rfl,rfl,paid⟩

theorem Choice.large (c : Choice A b β x C D W) : A ≤ C := by
  rw [← c.cost];exact Nat.le_add_right _ _

theorem Choice.prices (c : Choice A b β x C D W) :
    14 ≤ D ∧ 2*(D:ℤ)+β ≤ C ∧ C ≤ 2*(D:ℤ)+β+1 ∧
    19+6 ≤ W ∧ (W:ℤ)-2=C-(D:ℤ) ∧ W-6 < D ∧ D ≤ C := by
  rw [c.depth,c.width]
  exact c.data.prices c.large

theorem Choice.inside (c : Choice A b β x C D W) : A ≤ x%2^(W-6) := by
  have paid := c.high
  rw [c.width] at paid ⊢
  exact c.data.inside c.reach c.same c.cost paid

theorem Choice.full (c : Choice A b β x C D W) : A ≤ x%2^W := by
  have bound := Nat.mod_le (x%2^W) (2^(W-6))
  rw [Nat.mod_mod_of_dvd x (pow_dvd_pow 2 (Nat.sub_le W 6))] at bound
  exact c.inside.trans bound

theorem Choice.copy (c : Choice A b β x C D W) (same : k%2^W=x%2^W) :
    Choice A b β k C D W := by
  have old := c.prices
  have rem := Deep.trim (by omega : 19 ≤ W) same
  have bounds : A ≤ k%2^W := same.symm ▸ c.full
  have change := (c.data.dom.precision (parity_of_mod (by omega) same) (by omega : 1≤W)).mpr same
  have price := equal_cost c.full same.symm
  refine ⟨c.data,bounds.trans (Nat.mod_le _ _),rem.trans c.same,
    price.symm.trans c.cost,c.depth,c.width,?_⟩
  simpa using c.high.sub (change.of_le (by omega : (W:ℤ)-2 ≤ (W:ℤ)+1-(3:ℕ)))

theorem Choice.hit (c : Choice A b β x C D W) : Seed x A D := by
  have eq := c.data.fits c.large
  rw [← c.depth] at eq
  have power := c.data.square x c.same
  have cost : constantOrder x A=(C:ℤ) := by rw [Reentry.charge,c.cost]
  have bill := c.prices
  apply build (by omega)
  · exact ⟨c.reach,eq.1,power.ne,depth_eq β power (by omega) (by omega),c.high.of_le (by omega)⟩
  exact c.data.cap x D c.same bill.1 eq.2

theorem WindowData.from_seed (w : WindowData A b β) (parity : k%2=b%2) (s : Seed k A q) :
    Choice A b β k (Run.cost k A) q (length (Run.cost k A) β) := by
  have rem := w.forced parity s
  have need := locate (mature (by have := w.high;omega) s.1) s
  have level : q=atLevel (Run.cost k A) β := by
    rw [need.atDepth,Seeds.depth,(w.square k rem).eq,Reentry.charge,atLevel]
  have prices := w.prices (show A ≤ Run.cost k A from Nat.le_add_right _ _)
  refine ⟨w,need.within,rem,rfl,level,rfl,need.linear.of_le ?_⟩
  rw [Reentry.charge];omega

theorem Choice.match_short {C' D' W' : ℕ} (c : Choice A b β x C D W)
    (z : Choice A b β y C' D' W') (le : W ≤ W') : y%2^W=x%2^W ∧ C=C' := by
  have scope := c.prices
  have parity := parity_of_mod (by decide : 1 ≤ 19) (z.same.trans c.same.symm)
  have same := (c.data.dom.precision parity (by omega : 1 ≤ W)).mp
    ((c.high.sub (z.high.of_le (by omega))).of_le (by omega))
  exact ⟨same,(c.copy same).cost.symm.trans z.cost⟩

theorem Choice.unique {C' D' W' : ℕ} (c : Choice A b β x C D W)
    (z : Choice A b β y C' D' W') : C=C' ∧ D=D' ∧ W=W' ∧ y%2^W=x%2^W := by
  have bill : C=C' := by
    rcases le_total W W' with le|le
    · exact (c.match_short z le).2
    exact (z.match_short c le).2.symm
  subst C'
  exact ⟨rfl,c.depth.trans z.depth.symm,c.width.trans z.width.symm,
    (c.match_short z (c.width.trans z.width.symm).le).1⟩

theorem Choice.seeds (c : Choice A b β x C D W) (parity : k%2=b%2) :
    Seed k A q ↔ q=D ∧ k%2^W=x%2^W := by
  constructor
  · intro h
    have eq := c.unique (c.data.from_seed parity h)
    exact ⟨eq.2.1.symm,eq.2.2.2⟩
  rintro ⟨rfl,same⟩
  exact (c.copy same).hit

end Stripes.Lifted
