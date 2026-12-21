import Branching

/- A fixed list charges every probe at every input. Any postprocessing
   is allowed. A lower bound comes from two disjoint witness intervals. -/
noncomputable section
namespace FixedList
open Five ProbeTree ExamplePrice Skip Tracks

def bits (ps : List Test) (x : ℝ) := ps.map (fun p => bit p x)
def total (ps : List Test) := (ps.map Test.fee).sum
def valid (ps : List Test) (x : ℝ) := ∀ p ∈ ps, clear p x

variable {α : Type}

def checks (q : Mask → Bool → α) (ps : List Test) (post : List Bool → α) :=
  ∀ m j x, run m j x → valid ps x ∧ total ps ≤ Payout.budget m ∧ post (bits ps x) = q m j

def resolves (q : Mask → Bool → α) (ps : List Test) (post : List Bool → α) :=
  ∀ m j x, run m j x → valid ps x ∧ post (bits ps x) = q m j

theorem unpriced {q : Mask → Bool → α} {ps : List Test} {post : List Bool → α}
    (p : checks q ps post) : resolves q ps post := by
  intro m j x h
  exact ⟨(p m j x h).1,(p m j x h).2.2⟩

def compile : List Test → ProbeTree.Tree (List Bool)
  | [] => .leaf []
  | p :: ps => .ask p (relabel (List.cons false) (compile ps))
                    (relabel (List.cons true) (compile ps))

theorem compile_eval (ps : List Test) (x : ℝ) :
    eval (compile ps) x = bits ps x := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [compile,eval,map_eval,ProbeTree.next,ih,bits,List.map_cons]
    cases bit p x <;> rfl

theorem compile_cost (ps : List Test) (x : ℝ) :
    fees (compile ps) x = total ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp [compile,fees,map_fees,ProbeTree.next,ih,total]

theorem compile_ok (ps : List Test) (x : ℝ) :
    ok (compile ps) x ↔ valid ps x := by
  induction ps with
  | nil => simp [compile,ok,valid]
  | cons p ps ih =>
    simp [compile,ok,map_ok,ProbeTree.next,ih,valid]

theorem adapt {q : Mask → Bool → α} {ps : List Test} {post : List Bool → α}
    (h : checks q ps post) : certified q (relabel post (compile ps)) := by
  intro m j x hx
  obtain ⟨a,b,c⟩ := h m j x hx
  rw [map_ok,compile_ok,map_fees,compile_cost,map_eval,compile_eval]
  exact ⟨a,b,c⟩

theorem nonneg (ps : List Test) : 0 ≤ total ps := by
  rw [← compile_cost ps 0]
  exact ProbeTree.nonneg _ _

theorem member_price {p : Test} {ps : List Test} (h : p ∈ ps) : p.fee ≤ total ps := by
  induction ps with
  | nil => simp at h
  | cons a ps ih =>
    rw [show total (a::ps) = a.fee + total ps by simp [total]]
    rcases List.mem_cons.mp h with rfl|later
    · exact le_add_of_nonneg_right (nonneg _)
    · exact (ih later).trans (le_add_of_nonneg_left a.nonneg)

theorem pair_price {p q : Test} {ps : List Test} (hp : p ∈ ps) (hq : q ∈ ps)
    (hne : p ≠ q) : p.fee+q.fee ≤ total ps := by
  induction ps with
  | nil => simp at hp
  | cons a ps ih =>
    rw [show total (a::ps) = a.fee + total ps by simp [total]]
    rcases List.mem_cons.mp hp with e|l
    · subst a
      exact add_le_add le_rfl (member_price ((List.mem_cons.mp hq).resolve_left (Ne.symm hne)))
    rcases List.mem_cons.mp hq with e|r
    · subst a
      rw [add_comm]
      exact add_le_add le_rfl (member_price l)
    exact (ih l r).trans (le_add_of_nonneg_left a.nonneg)

theorem cut {ps : List Test} {x y : ℝ} (xy : x < y)
    (vx : valid ps x) (vy : valid ps y) (change : bits ps x ≠ bits ps y) :
    ∃ p ∈ ps, Meter.Meets noise p.fee x y p.mark := by
  have diff : ∃ p ∈ ps, bit p x ≠ bit p y := by
    by_contra! bad
    exact change (List.map_congr_left bad)
  obtain ⟨p,hp,ne⟩ := diff
  have l := vx p hp
  have r := vy p hp
  refine ⟨p,hp,?_⟩
  cases a : bit p x <;> cases b : bit p y
  · exact False.elim (ne (a.trans b.symm))
  · exact ordered_cut a b l r
  · have k := ordered_cut b a r l
    exact False.elim (xy.not_ge (k.1.trans k.2.1).le)
  · exact False.elim (ne (a.trans b.symm))

theorem pay {a b k E w lower : ℝ} (m : Meter.Meets noise E a b k)
    (ep : 0 ≤ E) (width : b-a ≤ w) (price : lower*w^2 < 4*noise) :
    lower < E := by
  have p := m.1.trans m.2.1
  have g := (Meter.midpoint p ep).mp ⟨k,m⟩
  by_contra! bad
  have sq := pow_le_pow_left₀ (sub_nonneg.mpr p.le) width 2
  exact price.not_ge (g.trans (mul_le_mul bad sq (sq_nonneg _) (ep.trans bad)))

/-- These endpoints are attained by actual perturbations, not just
    outer bounds of the interval calculation. -/
theorem left_pair :
    ∃ x y, run normal true x ∧ run normal false y ∧
      x < y ∧ y < 0.5 ∧ y-x ≤ 0.000379122 := by
  obtain ⟨⟨t,z,ht,hz,_,p⟩,⟨v,w,hv,hw,_,q⟩⟩ :=
    Meet.endpoint Tolerance.sign_ok (d:=0.0000000005) (by norm_num [Flow.small])
  have allowed {z : ℕ → ℝ} (h : Flow.band 1 0.0000000005 z) : Reflow.errors 500 z := by
    intro i
    obtain ⟨a,b⟩ := h i
    rw [abs_le]
    norm_num [Tubes.rate,Tubes.S] at *
    exact ⟨by linarith,by linarith⟩
  refine ⟨_,_,⟨t,z,ht,allowed hz,rfl⟩,⟨v,w,hv,allowed hw,rfl⟩,?_⟩
  rw [endLevel,endLevel,Skip.control,Skip.control]
  change Wake.level Leaky.b t z 17 < Wake.level Leaky.a v w 17 ∧
    Wake.level Leaky.a v w 17 < 0.5 ∧
    Wake.level Leaky.a v w 17-Wake.level Leaky.b t z 17 ≤ 0.000379122
  rw [p,q,Meet.lower,Meet.upper]
  obtain ⟨l,u,r,s⟩ := Price.levels
  obtain ⟨a,b,c⟩ := Tolerance.multiplier
  exact ⟨by linarith,by linarith,by linarith⟩

theorem right_pair :
    ∃ x y, run only16 true x ∧ run Skip.both true y ∧
      1 < x ∧ x < y ∧ y-x ≤ 0.003681 := by
  have aux {x y : ℝ} (p : Tubes.holds (exactBox only16 true) x)
      (q : Tubes.holds (exactBox Skip.both true) y) :
      1 < x ∧ x < y ∧ y-x ≤ 0.003681 := by
    obtain ⟨a,b⟩ := p
    obtain ⟨c,d⟩ := q
    norm_num [exactBox,only16,Skip.both,Tubes.S] at a b c d
    exact ⟨by linarith,by linarith,by linarith⟩
  exact ⟨_,_,quiet_ok only16 true,quiet_ok Skip.both true,
    aux (nominal_end _ _) (nominal_end _ _)⟩

theorem two_bills {ps : List Test} {q : Mask → Bool → α} {post : List Bool → α}
    (p : resolves q ps post) (a : q normal true ≠ q normal false)
    (b : q only16 true ≠ q Skip.both true) : 0.6304 < total ps := by
  obtain ⟨x,y,hx,hy,xy,yl,dist⟩ := left_pair
  obtain ⟨u,v,hu,hv,ul,uv,dist'⟩ := right_pair
  obtain ⟨tx,lx⟩ := p _ _ _ hx
  obtain ⟨ty,ly⟩ := p _ _ _ hy
  obtain ⟨tu,lu⟩ := p _ _ _ hu
  obtain ⟨tv,lv⟩ := p _ _ _ hv
  obtain ⟨i,hi,c⟩ := cut xy tx ty (fun eq => a (lx.symm.trans ((congrArg post eq).trans ly)))
  obtain ⟨j,hj,d⟩ := cut uv tu tv (fun eq => b (lu.symm.trans ((congrArg post eq).trans lv)))
  have ij : i ≠ j := by
    intro e
    subst j
    linarith only [c.2.1,d.1,yl,ul]
  have left : 0.62381 < i.fee := pay c i.nonneg dist (by norm_num [noise,kB])
  have right : 0.00661 < j.fee := pay d j.nonneg dist' (by norm_num [noise,kB])
  linarith only [left,right,pair_price hi hj ij]

theorem restriction {ps : List Test} {q : Mask → Bool → α} {post : List Bool → α}
    (p : checks q ps post) : q normal true = q normal false ∨ q only16 true = q Skip.both true := by
  by_contra! h
  have bound := (p _ _ _ (quiet_ok normal false)).2.1
  linarith only [two_bills (unpriced p) h.1 h.2,bound,bank_cap]

end FixedList
