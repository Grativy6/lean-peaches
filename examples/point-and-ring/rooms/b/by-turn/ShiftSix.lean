import Directed

/-! Two previously sufficient question families can jointly miss a question.
Turn labels a,b,c,d,e stand for 1–1,1–2,2–3,3–3,1–3 respectively.
Alice supplies a and optionally e. Ben and Cara both supply b,c,d. -/
noncomputable section
namespace RingLab.ByTurn
open Real Finset RingLab.Mixture RingLab.Gauge RingLab.Band RingLab.Withdraw

inductive Leg | a | b | c | d | e deriving DecidableEq

/-- Either of the two paths suffices to replace the long turn when
Alice's evidence counts on both it and the first singleton. -/
theorem alternative (miss : Option Leg) :
    (miss ≠ some .a ∧ miss ≠ some .c) ∨ (miss ≠ some .b ∧ miss ≠ some .d) := by
  cases miss with
  | none => simp
  | some x => cases x <;> simp

theorem nominal (miss : Option Leg) (one two three : Prop) (enough : one ∧ two ∧ three) :
    (one ∧ two ∧ miss ≠ some .b) ∨ (two ∧ three ∧ miss ≠ some .c) := by
  rcases alternative miss with h|h
  · exact Or.inr ⟨enough.2.1,enough.2.2,h.2⟩
  · exact Or.inl ⟨enough.1,enough.2.1,h.1⟩

/-- Shift every clock mark by six. Pressure at 6 leads exactly to 13.
Ignore 1–2 and exclude Alice on 1–1 alone. -/
def remaining (F : World) :=
  reading 6 F ≤ reading 6 original ∧
  record 7 13 original ≤ record 7 13 F ∧
  record 9 13 original ≤ record 9 13 F

def long (F : World) := record 6 13 original ≤ record 6 13 F

theorem recover_all {F : World} (paid : remaining F) (last : long F) :
    recovered F ∧ Located F := by
  let a : Time := ⟨6,by norm_num⟩
  let b : Time := ⟨13,by norm_num⟩
  have match_ : endpoint a = b := by
    ext
    norm_num [a,b,endpoint,Axis.matchTime]
  have back : bound F (endpoint a) a := by
    rw [match_,reverse]
    exact last
  have done_ := close F a paid.1 back
  exact ⟨done_,at_band done_⟩

def broad : World :=
  ⟨g (fun _ : Unit => 5/2) (fun _ => 14) (1/2),Unit,inferInstance,
    fun _ => 5/2,fun _ => 14,fun _ => by norm_num,rfl⟩

theorem one_term (t : ℝ) :
    broad.val t = ω (5/2) (width 14 (1/2) t) := by
  funext q
  simp [broad,g]

theorem amounts :
    reading 6 original = 1/10976 ∧ reading 6 broad = 25/281216 ∧
    record 7 13 original = 3/224 ∧ record 7 13 broad = 3/224 ∧
    record 9 13 original = 1/140 ∧ record 9 13 broad = 1/128 ∧
    record 6 13 original = 1/56 ∧ record 6 13 broad = 7/416 := by
  have p : reading 6 broad = 25/281216 := by
    rw [reading,well,innerP,one_term,
      (atom (by norm_num [width]) (by norm_num [width]) _ _).2]
    norm_num [width]
  rw [p,(standard (by norm_num : (0:ℝ)≤6)).1]
  simp only [record,turn,one_term,original,classic]
  rw [one_turn (by norm_num) (by norm_num) (by norm_num),
      one_turn (by norm_num) (by norm_num) (by norm_num),
      one_turn (by norm_num) (by norm_num) (by norm_num),
      one_turn (by norm_num) (by norm_num) (by norm_num),
      one_turn (by norm_num) (by norm_num) (by norm_num),
      one_turn (by norm_num) (by norm_num) (by norm_num)]
  norm_num [widthAt]

theorem peak_ten (q : ℝ) (ne : q≠10) :
    Mixture.speed (broad.val 3) q < Mixture.speed (broad.val 3) 10 := by
  rw [one_term,show width (14:ℝ) (1/2) 3 = 20 by norm_num [width]]
  change speedSq (5/2) 20 q < speedSq (5/2) 20 10
  rw [show (10:ℝ) = 20/2 by norm_num]
  exact RingLab.unique (by norm_num) (by norm_num) (by norm_num;exact ne)

theorem counterexample : remaining broad ∧ ¬long broad ∧ ¬ Located broad := by
  obtain ⟨p,r,s,t,x,y,j,k⟩ := amounts
  refine ⟨?_,?_,?_⟩
  · rw [remaining,p,r,s,t,x,y]
    norm_num
  · rw [long,j,k]
    norm_num
  · rintro ⟨⟨q,hq,best⟩,loc⟩
    have edge := (loc q hq best).2
    exact (peak_ten q (by linarith)).not_ge (best 10 (by norm_num))

def decides (extra : Prop) :=
  ∀ F : World, remaining F → (extra → long F) → Located F

theorem separated : decides True ∧ ¬decides False := by
  refine ⟨fun _ h use => (recover_all h (use trivial)).2,?_⟩
  intro h
  exact counterexample.2.2 (h broad counterexample.1 False.elim)

#print axioms alternative
#print axioms nominal
#print axioms recover_all
#print axioms one_term
#print axioms amounts
#print axioms peak_ten
#print axioms counterexample
#print axioms separated
end RingLab.ByTurn
