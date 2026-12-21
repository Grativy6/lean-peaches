import Erasure

/- The balanced rule is both possible and deterministic from any
   full table. The closed construction is used to prove existence,
   not to schedule the trigger in Erasure.balanced. -/
noncomputable section
namespace Actuate
open Pattern Flow Reserve Erasure
variable {w v : Rates} {N b j n : ℕ}

theorem light_value (m : light w N j) (i : ℕ) (hi : light w N i) :
    w N i=w N j := le_antisymm (hi.2 j m.1) (m.2 i hi.1)

theorem half_law (m : light w N j) (l : N≤n) :
    light (Gradual.run w N (w N j)) n j ∧
    Gradual.run w N (w N j) n j = w N j*fair (n-N) := by
  have e : Gradual.run w N (w N j) n j = w N j*fair (n-N) := by
    rw [Gradual.value l j (m.1.trans l),ite_eq_left m.1,sub_self,zero_add]
  refine ⟨⟨m.1.trans l,?_⟩,e⟩
  intro i q
  rw [e,Gradual.value l i q]
  exact le_add_of_nonneg_left (by split;exact sub_nonneg.mpr (m.2 _ (by assumption));exact le_rfl)

theorem exists_rule (a : Law w) (f : full w N) (b : ℕ) :
    ∃ v, same w v N ∧ balanced v b N := by
  obtain ⟨j,m⟩ := light_exists w N
  let u := Gradual.run w N (w N j)
  let T := N+b+2
  have start : N≤T := by unfold T;omega
  have g : same w u N := Gradual.legal a (can_release a m)
  let v := once u T (u T j)
  have top : same u v T := once_law g.1 (can_release g.1 (half_law m start).1)
  have past : same w v N := by
    refine ⟨top.1,?_⟩
    exact fun t l i q => (top.2 t (l.trans start) i q).trans (g.2 t l i q)
  have early (k : ℕ) (l : N≤k) (p : k≤T) :
      light v k j ∧ v k j = w N j * fair (k-N) := by
    have h := half_law m l
    refine ⟨⟨h.1.1,?_⟩,(top.2 _ p _ h.1.1).trans h.2⟩
    intro i q
    rw [top.2 k p _ h.1.1,top.2 k p i q]
    exact h.1.2 i q
  have empty (k : ℕ) (gt : T<k) : v k j=0 := by
    simp [v,once,gt.not_ge,m.1.trans start]
  refine ⟨v,past,top.1,fun i l => (past.2 N le_rfl i l).symm ▸ f i l,?_⟩
  intro n l i mi
  rcases lt_trichotomy n T with lt|eq|gt
  · have x := early n l lt.le
    have y := early (n+1) (by omega) lt
    have h := congrArg (w N j * ·) (half (n-N))
    rw [mul_add,← show n+1-N = n-N+1 by omega,← x.2,← y.2] at h
    exact ⟨fun _ => by linarith only [h,Flow.split top.1 n j x.1.1,light_value x.1 i mi],
      fun trigger => (lt.not_ge (earliest trigger)).elim⟩
  · subst n
    have h := (early T start le_rfl).1
    exact ⟨fun no => (no (now b N)).elim,
      fun _ => by linarith only [Flow.split top.1 T j h.1,empty _ (Nat.lt_succ_self T),light_value h i mi]⟩
  have l' : j≤n := (m.1.trans start).trans gt.le
  have z : v n i = 0 := le_antisymm ((mi.2 j l').trans_eq (empty _ gt)) (top.1.nonneg n i mi.1)
  have z' : v (n+1) (n+1) = 0 := by
    linarith only [Flow.split top.1 n j l',empty _ gt,empty (n+1) (by omega)]
  simp [z,z']

theorem unique (a : balanced w b N) (g : balanced v b N) (match_at : ∀ r, r≤N → w N r=v N r) :
    ∀ n r, r≤n → w n r=v n r := by
  intro t
  rcases le_total t N with p|p
  · exact Settlement.previous a.1 g.1 N match_at t p
  induction t,p using Nat.le_induction with
  | base => exact match_at
  | succ t l ih =>
    obtain ⟨j,h⟩ := light_exists w t
    have k : light v t j := ⟨h.1,fun i q => by rw [← ih j h.1,← ih i q];exact h.2 i q⟩
    have e : w (t+1) (t+1)=v (t+1) (t+1) := by
      have r := a.2.2 _ l _ h
      have s := g.2.2 _ l _ k
      by_cases hit : risk b N t
      · rw [r.2 hit,s.2 hit,ih _ h.1]
      rw [r.1 hit,s.1 hit,ih _ h.1]
    intro r q
    rcases eq_or_lt_of_le q with eq|lt
    · rwa [eq]
    have old : r≤t := by omega
    linarith only [Flow.split a.1 t r old,Flow.split g.1 t r old,e,ih r old]

end Actuate
