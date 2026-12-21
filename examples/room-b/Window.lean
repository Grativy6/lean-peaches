import Controls

/- Classify all budgets at the observation. Below the first threshold,
   the report is impossible. Between thresholds it forces a stop.
   Beyond them the same observed past allows a full-support continuation. -/
noncomputable section
namespace Window
open Pattern Flow Moving Reserve Units Report Earned CanPay Erasure
variable {w v : Rates} {N b D H : ℕ}

def passes (w : Rates) (b N D : ℕ) :=
  ∃ v, same w v N ∧ accepts v b N D

def escapes (w : Rates) (b N D : ℕ) :=
  ∃ v, same w v N ∧ accepts v b N D ∧ positive v

def forces (w : Rates) (b N D : ℕ) :=
  passes w b N D ∧ ∀ v, same w v N → accepts v b N D → stops v (N+b+3)

theorem grow (a : Law w) (live : full w H) : ∃ v, same w v H ∧ positive v := by
  obtain ⟨j,m⟩ := light_exists w H
  have room := can_release a m
  have pos := live _ m.1
  refine ⟨_,Gradual.legal a room,?_⟩
  intro t r q
  rcases le_total t H with h|h
  · rw [(Gradual.legal a room).2 _ h r q]
    exact (live r (q.trans h)).trans_le (decreases a q h)
  rw [Gradual.value h r q]
  have low : 0 ≤ (if r≤H then w H r - w H j else 0) := by
    split
    · exact sub_nonneg.mpr (m.2 _ (by assumption))
    exact le_rfl
  exact add_pos_of_nonneg_of_pos low (mul_pos pos (Flow.pos _))

theorem full_cost {k : ℕ} (a : Law w) (c : counted w (N+k) D) (live : full w (N+k)) :
    funds w N D k := by
  have ok : available w (N+k) (1/(D:ℝ)) :=
    ⟨by positivity,fun i le => Credits.unit c le (live i le)⟩
  obtain ⟨l,g⟩ := once_law a ok
  intro r p
  have given : 1/(D:ℝ) ≤ (once w (N+k) (1/(D:ℝ))) (N+k+1) (N+k+1) := by simp [once]
  have enough := Credits.pay (N:=N) (d:=k) l given r p
  have eq := g N (by omega) r p
  have z := l.nonneg (N+k+1) r (by omega)
  have need : 2^k*(1/(D:ℝ)) ≤ w N r := by linarith only [enough,eq,z]
  have dp : (0:ℝ)<D := by exact_mod_cast c.1
  rw [← mul_div_assoc,mul_one] at need
  exact (div_le_iff₀' dp).mp need

theorem transfer (s : same w v N) (h : funds v N D b) : funds w N D b := by
  intro i p
  rw [← s.2 _ le_rfl i p]
  exact h i p

theorem more (s : same w v N) (p : accepts v b N D) (live : full v (N+b+3)) :
    funds w N D (b+3) := by
  have c := (bridge.mp p).2.1
  rw [show N+b+3=N+(b+3) by omega] at live c
  exact transfer s (full_cost s.1 c live)

theorem escape_iff (a : Law w) (c : counted w N D) :
    escapes w b N D ↔ funds w N D (b+3) := by
  constructor
  · rintro ⟨v,s,p,full⟩
    exact more s p (full _)
  intro cost
  obtain ⟨v,s,k,change⟩ := (funded_iff a c).mpr cost
  have f : full v (N+b+3) := Maximin.open_before s.1 change (by omega)
  have val := count_before s.1 (show N+b+3≤N+(b+3)+1 by omega) k
  obtain ⟨u,e,l⟩ := grow s.1 f
  have agree : same w u N :=
    ⟨e.1,fun n q r h => (e.2 _ (by omega) r h).trans (s.2 n q r h)⟩
  have val' : counted u (N+b+3) D := by
    refine ⟨val.1,fun r q => ?_⟩
    rw [e.2 _ le_rfl r q]
    exact val.2 r q
  exact ⟨u,agree,bridge.mpr ⟨e.1,val',l _ _ (by omega),l _ _ le_rfl⟩,l⟩

theorem forced_iff (a : Law w) (c : counted w N D) :
    forces w b N D ↔
      funds w N D (b+2) ∧ (2:ℝ)^(b+2)<D*w N 0 ∧ ¬funds w N D (b+3) := by
  constructor
  · rintro ⟨ok,univ⟩
    have allow := (visible_iff a c).mp ok
    refine ⟨allow.1,allow.2,fun much => ?_⟩
    obtain ⟨v,s,p,g⟩ := (escape_iff (b:=b) a c).mpr much
    exact (g _ _ le_rfl).ne' ((univ v s p).2.2 _ le_rfl)
  rintro ⟨cost,q,limit⟩
  refine ⟨(visible_iff a c).mpr ⟨cost,q⟩,?_⟩
  intro v s p
  refine ⟨by omega,(bridge.mp p).2.2.2,fun n l => ?_⟩
  by_contra openNow
  have pos := lt_of_le_of_ne (s.1.nonneg (n+1) (n+1) le_rfl) (Ne.symm openNow)
  exact limit (more s p (Maximin.open_before s.1 pos (by omega)))

theorem band {j : ℕ} (a : Law w) (c : counted w N D) (low : light w N j) :
    forces w 0 N D ↔ 4 ≤ D*w N j ∧ 4 < D*w N 0 ∧ D*w N j < 8 := by
  rw [forced_iff a c,light_only low,light_only low]
  norm_num

end Window
