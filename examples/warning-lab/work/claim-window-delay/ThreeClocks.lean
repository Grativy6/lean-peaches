import Seventeen

namespace Window.Delay

def three : List Clock := [⟨19,18⟩,⟨37,36⟩,⟨67,66⟩]

def sampleRows : List ℕ :=
  [38,39,41,43,44,47,69,71,76,77,79,135,139,142,143,194,263,271,272,527,1039]

def Handles (xs : List Clock) := ∀ n∈sampleRows, reject 17 n xs=true

theorem three_work : Checked 17 three ∧ Handles three := by
  unfold Checked Handles
  decide +kernel

theorem pair_iff (k n : ℕ) (a b : Clock) :
    reject k n [a,b]=true ↔ disagrees k n a b=true := by
  simp only [reject,List.any_cons,List.any_nil,Bool.or_false,Bool.or_eq_true,disagrees,
    decide_eq_true_eq]
  rw [Nat.gcd_comm b.period a.period]
  tauto

theorem modulus_one (a : Clock) (ok : Valid 17 a) (eq : a.modulus=1) :
    a.period=1 := by
  have tick := ok.1
  rw [eq] at tick
  have := tick.1
  by_contra ne
  have h := tick.2.2 ⟨1,by omega⟩ (by simp [Nat.ModEq])
  contradiction

theorem shared_meter (a : Clock) (ok : Valid 17 a)
    (works : ∀ n∈sampleRows, n%a.modulus≤17) :
    a.modulus=1 ∨ a.modulus=19 := by
  have upper : a.modulus≤38 := le_of_not_gt (by
    intro gt
    have h := works 38 (by decide)
    rw [Nat.mod_eq_of_lt gt] at h
    omega)
  have finite : ∀ m : Fin 39, m.val.Coprime (17:ℕ).factorial →
      41%m.val≤17 → 47%m.val≤17 → 69%m.val≤17 → 142%m.val≤17 →
        m.val=1 ∨ m.val=19 := by decide +kernel
  exact finite ⟨a.modulus,Nat.lt_succ_of_le upper⟩ ok.2.2 (works 41 (by decide)) (works 47 (by decide))
    (works 69 (by decide)) (works 142 (by decide))

theorem no_two (a b : Clock) (valid : Checked 17 [a,b]) : ¬Handles [a,b] := by
  intro accept
  have good := fun n h => (pair_iff _ _ _ _).mp (accept n h)
  simp only [disagrees,decide_eq_true_eq] at good
  have A := valid a (by simp)
  have B := valid b (by simp)
  have l := shared_meter a A (fun n h => (good n h).1)
  have r := shared_meter b B (fun n h => (good n h).2.1)
  have fail := (good 38 (by decide)).2.2
  rcases l with u|u
  · simp [modulus_one a A u] at fail
  rcases r with v|v
  · simp [modulus_one b B v] at fail
  · simp [u,v] at fail

theorem three_minimum (cs : List Clock) (valid : Checked 17 cs) (cover : Handles cs) :
    3≤cs.length := by
  rcases cs with _|⟨a,_|⟨b,_|⟨c,t⟩⟩⟩
  · have := cover 38 (by decide)
    contradiction
  · have := cover 38 (by decide)
    simp [reject,disagrees] at this
  · exact (no_two a b valid cover).elim
  · simp

theorem exact_minimum (m : ℕ) :
    (∃ cs, Checked 17 cs ∧ Handles cs ∧ cs.length≤m) ↔ 3≤m := by
  exact ⟨fun ⟨cs,ok,works,l⟩ => (three_minimum cs ok works).trans l,
    fun budget => ⟨three,three_work.1,three_work.2,budget⟩⟩

end Window.Delay
