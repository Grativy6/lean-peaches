import CanPay
import Realize

/- What breaks when an assumption is removed? The quiet case buys
   exactly one additional unit. A count at the observation alone
   cannot buy a final change, even with the entire earlier ledger. -/
noncomputable section
namespace Controls
open Pattern Flow Moving GapWord Reserve Units Settlement Report Earned
variable {w : Rates} {N D b K : ℕ}

/-- No quiet condition. -/
def bare (w : Rates) (b N D : ℕ) :=
  Law w ∧ ∃ K, counted w K D ∧ lost w b N K

theorem bare_at (a : bare w b N D) :
    counted w (N+b+3) D ∧ 0<w (N+b+3) (N+b+3) := by
  obtain ⟨h,K,c,l⟩ := a
  obtain ⟨r,g,k,pos⟩ := evidence l
  exact ⟨count_before h (g.trans k) c,
    pos.trans_le ((decreases h le_rfl k).trans (move_before h g))⟩

theorem bare_lower (a : bare w b N D) : 2^(N+b+2) ≤ D := by
  obtain ⟨c,pos⟩ := bare_at a
  have u := Credits.unit c le_rfl pos
  have h := (div_le_iff₀' (show (0:ℝ)<D by exact_mod_cast c.1)).mp u
  have one := TwoEnds.total a.1 (N+b+2)
  have tail := (FollowUp.bounded a.1 (Nat.le_succ (N+b+2))).1
  have up := (mul_le_mul_of_nonneg_left h (show (0:ℝ)≤2^(N+b+2) by positivity))
  have cap : (2:ℝ)^(N+b+2)*w (N+b+3) (N+b+3)≤1 := by linarith only [one,tail]
  exact_mod_cast (show (2:ℝ)^(N+b+2)≤D by
    linarith only [up,mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (α:=ℝ) D)])

theorem bare_sharp (N b : ℕ) : bare (stop (N+b+3)) b N (2^(N+b+2)) := by
  let t := N+b+2
  let v := stop (t+1)
  have pos : 0 < v (t+1) (t+1) := by
    simp [v,stop,size]
  have r := witness (w:=v) (b:=b) (List.replicate N false) (by simpa using pos)
  refine ⟨Settlement.legal _,t+1,⟨by positivity,?_⟩,by simpa using r⟩
  intro i _
  by_cases same : i=t+1
  · subst i
    exact ⟨1,by simp [stop,size,t]⟩
  exact ⟨0,by simp [stop,show i≠N+b+3 from same,t]⟩

theorem bare_no_quiet (h : bare w b N (2^(N+b+2))) : w (N+b+3) 0=0 := by
  have z := h.1.nonneg (N+b+3) 0 (by omega)
  apply le_antisymm _ z
  by_contra! pos
  obtain ⟨p,q⟩ := bare_at h
  have a : accepts w b N (2^(N+b+2)) := bridge.mpr ⟨h.1,p,pos,q⟩
  have := lower a
  omega

theorem bare_stops (h : bare w b N (2^(N+b+2))) : stops w (N+b+3) := by
  refine ⟨by omega,(bare_at h).2,?_⟩
  intro n l
  have e := bare_no_quiet h
  have n' := Endpoints.freeze h.1 (Nat.zero_le _) e l (Nat.zero_le _)
  have n'' := Endpoints.freeze h.1 (Nat.zero_le _) e (l.trans (Nat.le_succ _)) (Nat.zero_le _)
  linarith only [Flow.split h.1 n 0 (by omega),n',n'']

/-- The same early counts and full prefix ledger through the last
    pre-collision gap allow a continuation with no final change. -/
theorem twins (a : optimal w b N D) :
    ∃ v, same w v (N+b+2) ∧ counted v N D ∧
      lost v b N (N+b+3) ∧ 0<v (N+b+3) 0 ∧
      ¬counted v (N+b+3) D ∧ ∀ t, ¬stops v t := by
  let t := N+b+2
  let v := Forked.continuing t
  have h : same w v t := Forked.twins (ends a)
  have pos : positive v := Forked.full t
  have c := (bridge.mp a.1).2.1
  have count : counted v N D := by
    have old := count_before a.1.1 (show N≤N+b+3 by omega) c
    refine ⟨old.1,fun r l => ?_⟩
    rw [h.2 N (by unfold t;omega) r l]
    exact old.2 r l
  have yes := pos (N+b+3) (N+b+3) le_rfl
  have alive := pos (N+b+3) 0 (Nat.zero_le _)
  have contact := witness (w:=v) (b:=b) (List.replicate N false) (by simpa using yes)
  have no (x) (s : stops v x) : False := (pos _ _ le_rfl).ne' (s.2.2 x le_rfl)
  refine ⟨v,h,count,by simpa using contact,alive,?_,no⟩
  intro after
  have accepted : accepts v b N D := bridge.mpr ⟨h.1,after,alive,yes⟩
  exact no _ (final_change (w:=v) (D:=D) (b:=b) (N:=N) ⟨accepted,a.2⟩)

end Controls
