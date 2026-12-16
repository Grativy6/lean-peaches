import Menu

/-! A fixed batch pays for every question on the list. A following
reader has an available list and pays only for the questions actually used
in the worst case. A no-repeat rule forbids duplicate numerical entries. -/
namespace MissingReply

def Fixed (n e f h : ℕ) (once : Bool) :=
  ∃ xs, (once = true → xs.Nodup) ∧ xs.length ≤ h ∧
    exactOn (reply n) xs (start f) e

def Moving (n e f h : ℕ) (once : Bool) :=
  ∃ xs, (once = true → xs.Nodup) ∧ win (reply n) h xs (start f) e

theorem supply {n : ℕ} (pos : 1 ≤ n) (e f : ℕ) {once : Bool}
    (ok : once = true → gap e f ≤ 4) :
    ∃ xs, (once = true → xs.Nodup) ∧ xs.length = fixedCost e f ∧
      fits (reply n) xs (start f) e := by
  cases once with
  | true =>
    have lim := ok rfl
    exact ⟨takeCost n (gap e f),fun _ => (no_duplicates pos).take,
      available_length n e f lim,sufficient pos e f lim⟩
  | false =>
    exact ⟨_,by simp,length_balanced _ _ _ _ _,balanced_ok _ (low_targets pos) e f⟩

theorem fixed_price {n : ℕ} (pos : 1 ≤ n) (e f h : ℕ) (once : Bool) :
    Fixed n e f h once ↔ fixedCost e f ≤ h ∧ (once = true → gap e f ≤ 4) := by
  constructor
  · rintro ⟨xs,fresh,le,works⟩
    have fit := (fixed_iff ..).mp works
    exact ⟨(batch_lower _ fit).trans le,fun one => fresh_limit (fresh one) fit⟩
  · rintro ⟨le,ok⟩
    obtain ⟨xs,fresh,len,fit⟩ := supply pos e f ok
    exact ⟨xs,fresh,len.trans_le le,(fixed_iff ..).mpr fit⟩

theorem follow_price {n : ℕ} (pos : 1 ≤ n) (e f h : ℕ) (once : Bool) :
    Moving n e f h once ↔ movingCost e f ≤ h ∧ (once = true → gap e f ≤ 4) := by
  constructor
  · rintro ⟨xs,fresh,ok⟩
    obtain ⟨fit,le⟩ := (moving_price ..).mp ok
    exact ⟨le,fun one => fresh_limit (fresh one) fit⟩
  · rintro ⟨le,ok⟩
    obtain ⟨xs,fresh,_,fit⟩ := supply pos e f ok
    exact ⟨xs,fresh,(moving_price ..).mpr ⟨fit,le⟩⟩

theorem envelope :
    Fixed 4 1 0 3 true ∧ ¬Fixed 4 1 0 2 false ∧
    Moving 4 2 0 4 true ∧ ¬Fixed 4 2 0 4 false ∧
    Fixed 4 0 1 5 true ∧ ¬Moving 4 0 1 4 false ∧
    (∀ h, ¬Moving 4 0 2 h true) := by
  simp only [fixed_price (n:=4) (by decide),follow_price (n:=4) (by decide)]
  simp [gap,fixedCost,movingCost]

#print axioms fixed_price
#print axioms follow_price
end MissingReply
