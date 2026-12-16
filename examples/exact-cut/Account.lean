import Scores
import GamePrice

/-! Relate the compressed scores to each fixed source story.
The same loss is used before and after every update. -/
namespace OneLoss
open MissingReply (Model Test)

def predicted (s : Scores) (i j : Model) (loss : Option Address) : Bool :=
  if loss = some (i,(s i).side) then false else decide (i ≠ j)

theorem credit_step {s : Scores} (ok : Good s) (i j : Model)
    (b : Bool) (loss : Option Address) :
    credit (update s i b) j loss = credit s j loss +
      if i ≠ j ∧ loss = some (i,(s i).side) then (if b then -1 else 1) else 0 := by
  cases loss with
  | none => simp [credit]
  | some x =>
    obtain ⟨k,side⟩ := x
    by_cases same : k=i
    · subst k
      by_cases self : i=j
      · subst j; simp [credit]
      simp [credit,self,Ne.symm self,update,Pair.record (ok.legal i)]
    simp [credit,same,update]

theorem pay {s : Scores} (ok : Good s) (i j : Model)
    (b : Bool) (loss : Option Address) :
    cost (update s i b) j loss = cost s j loss +
      if predicted s i j loss = b then 0 else 1 := by
  unfold cost predicted
  rw [credit_step ok,(ok.counters i b).2]
  by_cases self : j=i
  · subst j
    simp only [update,Function.update_self,(Pair.next (ok.legal i) b).2.2.2]
    cases b <;> simp; omega
  have ne := Ne.symm self
  have same : update s i b j = s j := Function.update_of_ne self ..
  rw [same]
  by_cases miss : loss = some (i,(s i).side) <;>
    cases b <;> simp [miss,ne] <;> omega

variable {Q : Type} [DecidableEq Q]

/-- The menu only needs six distinct useful addresses. Other questions
are allowed in the lower bound. -/
structure Pairs (ask : Test Q) (tag : Address → Q) : Prop where
  inj : Function.Injective tag
  means : ∀ (x : Address) (j : Model), ask (tag x) j = decide (x.1 ≠ j)

variable {ask : Test Q} {tag : Address → Q}

omit [DecidableEq Q] in
theorem Pairs.pull (h : Pairs ask tag) :
    ∃ project : Option Q → Option Address, ∀ loss x,
        project loss = some x ↔ loss = some (tag x) := by
  classical
  have each (loss : Option Q) : ∃ y : Option Address, ∀ x,
      y = some x ↔ loss = some (tag x) := by
    by_cases seen : ∃ x, loss = some (tag x)
    · obtain ⟨t,ht⟩ := seen
      refine ⟨some t,fun x => ?_⟩
      rw [ht,Option.some.injEq,Option.some.injEq,h.inj.eq_iff]
    exact ⟨none,fun x => iff_of_false (by simp) (fun eq => seen ⟨x,eq⟩)⟩
  choose f hi using each
  exact ⟨f,hi⟩

theorem Pairs.follows (h : Pairs ask tag) (f : ℕ) (project : Option Q → Option Address)
    (pull : ∀ loss x, project loss = some x ↔ loss = some (tag x))
    (horizon e : ℕ) (s : Scores) (ok : Good s) (files : Budget Q)
    (active : ∀ i loss, 0 < files i loss →
      cost s i (project loss) + files i loss ≤ (f:ℤ)+1)
    (enough : (3:ℤ)*f+3+e ≤ count s + horizon) :
    can ask horizon e files := by
  induction horizon generalizing s files e with
  | zero =>
    rw [can]
    intro i j x y px py
    exact unique ok f (by omega) (x:=project x) (y:=project y)
      (by have := active i x px; omega) (by have := active j y py; omega)
  | succ n ih =>
    obtain ⟨i,next⟩ := ok.pivot
    let a : Address := (i,(s i).side)
    rw [can]
    refine Or.inr ⟨tag a,fun er => ih (e-1) s ok files active (by omega),fun b => ?_⟩
    apply ih e (update s i b) (next b)
    · intro j loss live
      have truth : stored ask (tag a) j loss = predicted s i j (project loss) := by
        unfold stored predicted
        simp only [h.means,pull,a]
      rw [pay ok,←truth]
      unfold reviseFile at live ⊢
      have old := active j loss
      split_ifs at * <;> omega
    rw [(ok.counters i b).1]
    omega

theorem price_upper (pair : Pairs ask tag) (f e h : ℕ) (limit : e + 3*f + 3 ≤ h) :
    can ask h e (start Q f) := by
  obtain ⟨project,hp⟩ := pair.pull
  refine pair.follows f project hp h e _ begin_good _ ?_ ?_
  · intro i l _
    have z : credit (fun _ => empty) i (project l) = 0 := by
      cases project l with
      | none => rfl
      | some x => rcases x with ⟨k,_|_⟩ <;> simp [credit,empty,Pair.atSide]
    rw [cost,z]
    simp [totalNo,empty,start]
  simp only [count,Pair.ticks,empty]
  omega

theorem adaptive (pair : Pairs ask tag) (f e h : ℕ) :
    can ask h e (start Q f) ↔ e + 3*f + 3 ≤ h :=
  ⟨price_lower,price_upper pair f e h⟩

#print axioms pay
#print axioms adaptive
end OneLoss
