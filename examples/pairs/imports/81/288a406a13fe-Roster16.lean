import CountSixteen
namespace Window.Cuts
open ExactCut Ladder Mixed

abbrev Sheet := List ℕ
abbrev Tariff := ℕ → ℕ
def decodes (xs : Sheet) := solves 16 17 xs 1 1
def wins (xs : Sheet) := Mixed.distance 16 4 xs
def small (xs : Sheet) := wins xs ∧ xs.length=16
def exactCount (P : Sheet → Prop) (n : ℕ) :=
  ∃ s : Finset (Multiset ℕ), s.card=n ∧ ∀ xs : Sheet, (xs : Multiset ℕ)∈s ↔ P xs

theorem threshold (xs : Sheet) : decodes xs ↔ wins xs := Mixed.distance_iff

theorem floor (xs : Sheet) (h : wins xs) : 16 ≤ xs.length :=
  (minimum (by decide : 2≤16) (by decide : 16≤17) (by decide) 1 1).2 ⟨xs,rfl,(threshold xs).mpr h⟩

def a4 := ordinary 16
def b4 := inward 16
def c4 := reflected 16
def tip (x : ℕ) := if x<32 then 32 else 33
def block (x : ℕ) := eight 16 x
def r16 := relay 16
def s16 := reverseRelay 16
def posts := (List.range 66).filter (fun x => decide ((2≤x ∧ x<16) ∨
  (18≤x ∧ x<32) ∨ (34≤x ∧ x<48) ∨ (50≤x ∧ x<64)))
def regular (i j k : ℕ) (zs : Sheet) :=
  (∀ x∈zs, x∈posts) ∧ i+j+k+2*zs.length=4
def pieces := Ladder.pieces 16
def listed (xs : Sheet) :=
  (∃ i j k zs, regular i j k zs ∧ xs.Perm (pieces i j k zs)) ∨
    xs.Perm r16 ∨ xs.Perm s16

theorem post (x : ℕ) : x∈posts ↔ extra 16 x := by
  simp only [posts,List.mem_filter,List.mem_range,decide_eq_true_eq,extra,low,high]
  omega

theorem catalogue (xs : Sheet) : listed xs ↔ small xs := by
  rw [small,←threshold,decodes,←Ladder.six_visits.2,roster,Finset.mem_union,in_regular,in_twins]
  simp only [listed,regular,post,pieces,r16,s16,and_assoc]

theorem number : exactCount small 1949 := by
  refine ⟨roster 16,Ladder.six_visits.1,?_⟩
  intro xs
  rw [Ladder.six_visits.2,small,←threshold]
  rfl

def bill (p : Tariff) (xs : Sheet) := (xs.map p).sum

theorem rearrange (p : Tariff) {xs ys : Sheet} (h : xs.Perm ys) :
    bill p xs=bill p ys := (h.map _).sum_eq
theorem same_bills {xs ys : Sheet} (h : ∀ p,bill p xs=bill p ys) : xs.Perm ys := by
  have e (xs : Sheet) (x : ℕ) : bill (fun y => if y=x then 1 else 0) xs=xs.count x := by
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      unfold bill at ih ⊢
      simp [List.count_cons,ih,add_comm]
  rw [List.perm_iff_count]
  exact fun x => (e xs x).symm.trans ((h _).trans (e ys x))

@[simp] theorem add (p : Tariff) (xs ys : Sheet) : bill p (xs++ys)=bill p xs+bill p ys := by
  simp [bill]
theorem scale (p : Tariff) (n : ℕ) (xs : Sheet) : bill p (times xs n)=n*bill p xs := by
  induction n with
  | zero => simp [times,bill]
  | succ n ih => rw [times,add,ih,Nat.succ_mul]

theorem pieces_cost (p : Tariff) (i j k : ℕ) (zs : Sheet) :
    bill p (pieces i j k zs) =
    i*bill p a4+j*bill p b4+k*bill p c4+bill (fun x => bill p (block x)) zs := by
  have e : bill p (blocks 16 zs)=bill (fun x => bill p (block x)) zs := by
    induction zs with
    | nil => rfl
    | cons x s ih =>
      unfold blocks at ih ⊢
      rw [List.flatMap_cons,add,ih]
      rfl
  unfold pieces Ladder.pieces clean a4 b4 c4
  rw [add,add,add,e,scale,scale,scale]
end Window.Cuts
