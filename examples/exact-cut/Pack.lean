import Necessary

/-! Build the batches from three representative questions. -/
namespace MissingReply

variable {Q : Type} (ask : Test Q) {key : Model → Q}

def pack (key : Model → Q) (a b c : ℕ) :=
  List.replicate a (key 0) ++ List.replicate b (key 1) ++ List.replicate c (key 2)

theorem pack_length (a b c : ℕ) : (pack key a b c).length = a+b+c := by
  simp [pack,Nat.add_assoc]

theorem pack_cap (ok : targets ask key) {a b c e h : ℕ} {s : Stock}
    (ab : s 0 + s 1 + e ≤ a+b+1+h)
    (ac : s 0 + s 2 + e ≤ a+c+1+h)
    (bc : s 1 + s 2 + e ≤ b+c+1+h) :
    capacity ask h (pack key a b c) s e := by
  unfold targets at ok
  intro i j ne _ _
  fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | norm_num [pack,dist_append,copies,ok]
  all_goals omega

theorem pack_finish (ok : targets ask key) {s : Stock} {e h : ℕ}
    (all : live s) (low : room 0 h s e) : plan ask 1 h s e := by
  obtain ⟨t,price,rest⟩ := low
  unfold total at price
  simp only [threshold,Nat.mul_zero,Nat.zero_add] at rest
  unfold live at all
  rw [one_batch]
  refine ⟨pack key (s 0 + e/2) (s 1 + e/2) (s 2 + e - (e/2+1)),?_,?_⟩
  · rw [pack_length]
    omega
  apply pack_cap ask ok <;> omega

theorem last_pair (ok : targets ask key) {s : Stock} {e h : ℕ}
    (someGone : ¬live s) (enough : capacity ask h [] s e) :
    plan ask 1 h s e := by
  unfold live at someGone
  let pivot : Model := if s 0 = 0 then 1 else 0
  have contrast (i j : Model) (ne : i ≠ j) (li : 0 < s i) (lj : 0 < s j) :
      ask (key pivot) i ≠ ask (key pivot) j := by
    unfold targets at ok
    rw [ok,ok]
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim |   (simp at li lj; unfold pivot; split <;> first | decide | omega)
  rw [one_batch]
  refine ⟨List.replicate h (key pivot),by simp,?_⟩
  intro i j ne a b
  have eq := enough i j ne a b
  have z : dist ask [] i j = 0 := rfl
  rw [copies,ite_eq_right (contrast i j ne a b)]
  omega

theorem extra {r e h : ℕ} {s : Stock} (yes : plan ask r h s e) :
    plan ask (r+1) h s e := by
  exact ⟨[],by simp,yes⟩

theorem any_rounds {e h : ℕ} {s : Stock} (yes : plan ask 1 h s e) (r : ℕ) :
    plan ask (r+1) h s e := by
  induction r with
  | zero => exact yes
  | succ r ih => exact extra ask ih

def changing (xs : List Q) := ∀ x ∈ xs, ∃ i j, ask x i ≠ ask x j

theorem not_constant (ok : targets ask key) (a b c : ℕ) :
    changing ask (pack key a b c) := by
  unfold targets at ok
  intro x mem
  simp [pack] at mem
  rcases mem with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  · exact ⟨0,1,by simp [ok]⟩
  · exact ⟨1,0,by simp [ok]⟩
  · exact ⟨2,0,by simp [ok]⟩

end MissingReply
