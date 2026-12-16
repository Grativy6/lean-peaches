import TightGroups

/-! Three pairs of cuts agree everywhere except at the two outer
landmarks and a different pair of ordinary addresses in each trial. -/
namespace Mixed
open ExactCut Seven MissingReply
variable {m e f : ℕ} {xs : List ℕ}

def extra (m x : ℕ) := low m x ∨ high m x

theorem extra_count (m : ℕ) (ys : List ℕ) :
    charge (extra m) ys = charge (low m) ys + charge (high m) ys := by
  unfold extra
  rw [add]
  unfold low high
  intros; omega

theorem ends (hm : 5 ≤ m) (ok : solves m (m+1) xs e f) :
    3*(gap e f) ≤ 3*(xs.count 1 + xs.count (4*m)) + charge (extra m) xs := by
  have size : 2 ≤ m := by omega
  let P := fun x => x = 2*m+2 ∨ x = 2*m+3
  let Q := fun x => x = 2*m-1 ∨ x = 2*m-2
  let R := fun x => x = m+2 ∨ x = 2*m+4
  have p : gap e f ≤ charge (fun x => x = 1 ∨ x = 4*m ∨ P x) xs := by
    apply from_pair size ok 0 (by decide) m (m+1) (by omega) (by omega)
    intro x
    simp only [a size,c size,visible,indexOf,P]
    split_ifs <;> omega
  have q : gap e f ≤ charge (fun x => x = 1 ∨ x = 4*m ∨ Q x) xs := by
    apply from_pair size ok 0 (by decide) (2*m-1) (2*m-2) (by omega) (by omega)
    intro x
    simp only [a size,c size,visible,indexOf,Q]
    split_ifs <;> omega
  have r : gap e f ≤ charge (fun x => x = 1 ∨ x = 4*m ∨ R x) xs := by
    apply from_pair size ok 0 (by decide) (m+2) (m+2) (by omega) (by omega)
    intro x
    simp only [a size,c size,visible,indexOf,R]
    split_ifs <;> omega
  rw [split_count,split_count] at p <;> try (unfold P; omega)
  rw [split_count,split_count] at q <;> try (unfold Q; omega)
  rw [split_count,split_count] at r <;> try (unfold R; omega)
  have t : charge (fun x => P x ∨ Q x ∨ R x) xs ≤ charge (extra m) xs := by
    apply mono
    unfold extra low high P Q R
    intros; omega
  rw [add (by unfold P Q R; intros; omega),add (p:=Q) (q:=R) (by unfold Q R; intros; omega)] at t
  omega

theorem one_spare (hm : 5 ≤ m) (ok : solves m (m+1) xs e f)
    (grp : Tight m (gap e f) xs) (small : gap e f ≤ 3) :
    charge (extra m) xs ≤ 1 ∧ gap e f ≤ xs.count 1 + xs.count (4*m) := by
  have h := ends hm ok
  have k := extra_count m xs
  obtain ⟨l,r⟩ := center_capacity (by omega) ok grp
  have p := grp.ll
  have q := grp.rr
  omega

theorem discount (hm : 5 ≤ m) (ok : solves m (m+1) xs e f)
    (grp : Tight m (gap e f) xs) :
    2*gap e f ≤ xs.count m + xs.count (3*m+1) + gap e f / 4 := by
  have size : 2 ≤ m := by omega
  have p : gap e f ≤ charge (fun x => x = m ∨ x = 2*m-1) xs := by
    apply from_pair size ok 1 (by decide) (2*m-1) (2*m-1) (by omega) (by omega)
    intro x
    simp only [b size,c size,visible,indexOf]
    split_ifs <;> omega
  have q : gap e f ≤ charge (fun x => x = m ∨ x = 3*m+2) xs := by
    apply from_pair size ok 1 (by decide) (2*m-1) (2*m) (by omega) (by omega)
    intro x
    simp only [b size,c size,visible,indexOf]
    split_ifs <;> omega
  have r : gap e f ≤ charge (fun x => x = 3*m+1 ∨ x = 2*m+2) xs := by
    apply from_pair size ok 1 (by decide) m m (by omega) (by omega)
    intro x
    simp only [b size,c size,visible,indexOf]
    split_ifs <;> omega
  have s : gap e f ≤ charge (fun x => x = 3*m+1 ∨ x = m-1) xs := by
    apply from_pair size ok 1 (by decide) m (m-1) (by omega) (by omega)
    intro x
    simp only [b size,c size,visible,indexOf]
    split_ifs <;> omega
  rw [split_count,single] at p q r s <;> try omega
  let guards := fun x => x=2*m-1 ∨ x=3*m+2 ∨ x=2*m+2 ∨ x=m-1
  let tailPair := fun x => x=m+2 ∨ x=2*m+4
  have edge : gap e f ≤ charge (fun x => x=1 ∨ x=4*m ∨ tailPair x) xs := by
    apply from_pair size ok 0 (by decide) (m+2) (m+2) (by omega) (by omega)
    intro x
    simp only [a size,c size,visible,indexOf,tailPair]
    split_ifs <;> omega
  rw [split_count,split_count] at edge <;> try (unfold tailPair;omega)
  have inc : charge (fun x => guards x ∨ tailPair x) xs ≤ charge (extra m) xs := by
    apply mono
    unfold guards tailPair extra low high
    intros; omega
  rw [add (by unfold guards tailPair;intros;omega)] at inc
  unfold guards at inc
  rw [split_count,split_count,split_count,single] at inc <;> try omega
  have parts := extra_count m xs
  have L := grp.ll
  have H := grp.rr
  obtain ⟨l,h⟩ := center_capacity (by omega) ok grp
  omega

theorem quarters (hm : 5 ≤ m) (ok : solves m (m+1) xs e f)
    (grp : Tight m (gap e f) xs) (small : gap e f ≤ 3) :
    xs.count m = gap e f ∧ xs.count (3*m+1) = gap e f := by
  have t := discount hm ok grp
  have n := grp.nn
  have v := grp.ss
  omega
end Mixed
