import MemoryPrice

noncomputable section
namespace Window.FiniteHits
open Window.Warning Window.Warning.Lift Window.K

theorem no_single (b states : ℕ) : ¬ Recover (Trace 1 b) 1 states := by
  intro h
  obtain ⟨save,good⟩ := (recover_iff _ _ _).mp h
  let d := periodSize 1 b
  have p : 0<d := period_pos _ _
  have u : states+1≤states := by
    apply WispCapacity.capacity (fun i : Fin (states+1) => save (i.val*d))
    intro i j eq
    have same : Trace 1 b (i.val*d) = Trace 1 b (j.val*d) :=
      (trace_meter (by decide : 0<1) b _ _).mpr (by simp [d])
    have a := good _ _ same eq
    rcases lt_trichotomy i j with lt|e|gt
    · exact (singles (Nat.mul_lt_mul_of_pos_right lt p) a).elim
    · exact e
    · exact (singles (Nat.mul_lt_mul_of_pos_right gt p) a.symm).elim
  omega

theorem zero_states (b states : ℕ) : Recover (Trace 0 b) 0 states ↔ 2≤states := by
  rw [recover_iff]
  constructor
  · rintro ⟨save,good⟩
    have same : Trace 0 b 0 = Trace 0 b 1 := by funext t;simp [Trace,zero_limit]
    by_contra! small
    have eq : save 0=save 1 := Fin.ext (by omega)
    have bad := congrFun (good _ _ same eq) 0
    simp [Signal,zero_iff] at bad
  · intro enough
    refine ⟨fun i => ⟨min i 1,by omega⟩,?_⟩
    intro x y _ eq
    have e : min x 1=min y 1 := congrArg Fin.val eq
    funext t
    apply propext
    rw [Signal,Signal,zero_iff,zero_iff]
    omega

theorem finite_memory_iff (k b : ℕ) :
    (∃ states, Recover (Trace k b) k states) ↔ k≠1 := by
  constructor
  · rintro ⟨states,h⟩ rfl
    exact no_single _ _ h
  · intro ne
    by_cases zero : k=0
    · subst k
      exact ⟨2,(zero_states _ _).mpr le_rfl⟩
    obtain ⟨N,h⟩ := (last_exists k).mpr (by omega)
    exact ⟨_,(exact_states h b _).mpr le_rfl⟩

theorem last_two : Last 2 90 := by
  refine ⟨(two_iff _).mpr (Or.inr rfl),?_⟩
  intro n hit
  have := (two_iff _).mp hit
  omega

theorem last_three : Last 3 23 := by
  refine ⟨(three_iff _).mpr (Or.inr rfl),?_⟩
  intro n hit
  have := (three_iff _).mp hit
  omega

theorem one_threshold {k N : ℕ} (h : Last k N) (b : ℕ) :
    Recover (Trace k b) k 2 ↔ N.log2 < k.log2+b := by
  rw [one_more_bit h,←not_le,←not_le (a:=k.log2+b)]
  have e := (power_iff _ _).mp h.1
  have pos : N≠0 := by omega
  have base : k≠0 := by have := (last_exists k).mp ⟨N,h⟩;omega
  rw [Nat.le_log2 pos]
  unfold periodSize
  split
  · rename_i zero
    have lo := Nat.log2_self_le base
    rw [zero,Nat.add_zero]
    omega
  · rfl

theorem six_bits (b : ℕ) : Recover (Trace 2 b) 2 2 ↔ 6≤b := by
  rw [one_threshold last_two]
  change 6 < 1+b ↔ _
  omega

theorem four_bits (b : ℕ) : Recover (Trace 3 b) 3 2 ↔ 4≤b := by
  rw [one_threshold last_three]
  change 4 < 1+b ↔ _
  omega

def strip (k b n : ℕ) (i : Fin k) := Trace k b n i.val

theorem short_record (k b states : ℕ) :
    Recover (strip k b) k states ↔ Recover (Trace k b) k states := by
  have e (x y : ℕ) : strip k b x = strip k b y ↔ Trace k b x=Trace k b y := by
    rw [←window_iff]
    exact ⟨fun h i lt => congrFun h ⟨i,lt⟩,fun h => funext (fun i => h i i.isLt)⟩
  simp only [recover_iff,e]

end Window.FiniteHits
