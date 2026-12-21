import Floor

/- The sharpness argument can keep all finite continuations alive.
   Release a common amount c in successive halves from every old
   pattern. The same positive tail is available to each new pattern. -/
noncomputable section
namespace Gradual
open Pattern Flow Settlement FollowUp Moving Reserve Floor
variable {N H j : ℕ} {w : Rates} {c x : ℝ}

def run (w : Rates) (N : ℕ) (c : ℝ) : Rates := fun t r =>
  if t≤N then w t r
  else (if r≤N then w N r-c else 0) + c*fair (t-N)

theorem value (h : N≤H) (r : ℕ) (l : r≤H) :
    run w N c H r = (if r≤N then w N r-c else 0) + c*fair (H-N) := by
  by_cases e : H=N
  · subst H
    simp [run,l,fair]
  simp [run,show ¬H≤N by omega]

theorem legal (h : Law w) (a : available w N c) : same w (run w N c) N := by
  refine ⟨⟨by simp [run,h.start],?_,(transport _).mpr ?_⟩,fun t l r _ => by simp [run,l]⟩
  · intro t r p
    unfold run
    split
    · exact h.nonneg _ _ p
    apply add_nonneg _ (mul_nonneg a.1 (pos _).le)
    split
    · exact sub_nonneg.mpr (a.2 _ (by assumption))
    exact le_rfl
  intro t r l
  by_cases e : t<N
  · simp only [run,ite_eq_left e.le,ite_eq_left (show t+1≤N by omega)]
    exact Flow.split h t r l
  have v : N≤t := by omega
  have u : N≤t+1 := by omega
  rw [value v r l,value u r (by omega),value u _ le_rfl,
    ite_eq_right (by omega : ¬t+1≤N),show t+1-N=t-N+1 by omega]
  have z := congrArg (fun b => c*b) (half (t-N))
  rw [mul_add] at z
  linarith

theorem full (p : positive w) (a : available w N c) (l : 0<c) :
    positive (run w N c) := by
  intro t r v
  unfold run
  split
  · exact p t r v
  apply add_pos_of_nonneg_of_pos _ (mul_pos l (pos _))
  split
  · exact sub_nonneg.mpr (a.2 _ (by assumption))
  exact le_rfl

theorem formula (h : Law w) (a : available w N c) (l : N≤H) :
    held (run w N c) N H = 1-2^N*c + 2^N*c*fair (H-N) := by
  obtain ⟨b,_,v,e⟩ := withdraw (legal h a) l
  have q := v 0 (by omega)
  rw [value l 0 (by omega),ite_eq_left (Nat.zero_le _)] at q
  rw [e,show b=c-c*fair (H-N) by linarith]
  ring

theorem approach (h : Law w) (a : available w N c) (pos : 0<c)
    {ε : ℝ} (e : 0<ε) : ∃ H, N≤H ∧ held (run w N c) N H < 1-2^N*c+ε := by
  have p : 0 < (2:ℝ)^N*c := by positivity
  obtain ⟨t,_,g⟩ := small 0 (div_pos e p)
  refine ⟨N+t,by omega,?_⟩
  rw [formula h a (by omega),Nat.add_sub_cancel_left]
  have v := (lt_div_iff₀ p).mp g
  linarith

theorem exact_total (h : Law w) (p : positive w) (m : light w N j) :
    (∀ v, same w v N → positive v → ∀ H, N≤H → x ≤ held v N H) ↔
    x ≤ 1-2^N*w N j := by
  constructor
  · intro g
    by_contra! u
    have b := can_release h m
    obtain ⟨t,l,v⟩ := approach h b (p _ _ m.1) (sub_pos.mpr u)
    linarith [g _ (legal h b) (full p b (p _ _ m.1)) t l]
  exact fun l v b _ t d => (total_floor h m).mpr l v b t d

theorem exact_quiet (h : Law w) (p : positive w) (m : light w N j) :
    (∀ v, same w v N → positive v → ∀ H, N≤H → x ≤ observe v H 0) ↔
    x ≤ w N 0-w N j := by
  constructor
  · intro g
    by_contra! u
    have b := can_release h m
    have t := p _ _ m.1
    obtain ⟨i,_,lt⟩ := small 0 (div_pos (sub_pos.mpr u) t)
    have z := g _ (legal h b) (full p b t) (N+i) (by omega)
    rw [observe,size,Nat.cast_one,one_mul,value (by omega) 0 (by omega),
      ite_eq_left (Nat.zero_le _),Nat.add_sub_cancel_left] at z
    linarith [(lt_div_iff₀ t).mp lt]
  intro e v g _ H l
  exact (row_floor h m (Nat.zero_le _)).mpr (by simpa [size]) v g H l

end Gradual
