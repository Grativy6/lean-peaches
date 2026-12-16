import Block

/-! To preserve all three candidates, reply with the majority bit.
When it would eliminate a candidate, spend a blank instead. A column
constant on all three is harmless. The potential charges that column
conservatively to all three. -/
namespace MissingReply

variable {Q : Type} (ask : Test Q)

def reserve (xs : List Q) (s : Stock) :=
  (xs.length + 1 - (dist ask xs 1 2 + s 0)) +
  (xs.length + 1 - (dist ask xs 0 2 + s 1)) +
  (xs.length + 1 - (dist ask xs 0 1 + s 2))

theorem dist_le (xs : List Q) (i j : Model) : dist ask xs i j ≤ xs.length :=
  List.length_filter_le _ _

theorem hold_step {s : Stock} (x : Q) (xs : List Q) (all : live s) :
    reserve ask xs s + 1 ≤ reserve ask (x::xs) s ∨
    ∃ b, live (revise s (ask x) b) ∧
      total s ≤ total (revise s (ask x) b) + 1 ∧
      reserve ask xs (revise s (ask x) b) ≤ reserve ask (x::xs) s := by
  have a := dist_le ask xs 1 2
  have b := dist_le ask xs 0 2
  have c := dist_le ask xs 0 1
  by_cases save : reserve ask xs s + 1 ≤ reserve ask (x::xs) s
  · exact Or.inl save
  right
  let v := ask x
  rcases (by cases v 0 <;> cases v 1 <;> cases v 2 <;> simp :
      v 1 = v 2 ∨ v 0 = v 2 ∨ v 0 = v 1) with eq|eq|eq
  · refine ⟨v 1,?_⟩
    change ask x 1 = ask x 2 at eq
    unfold v
    simp only [reserve,List.length_cons,dist_head,eq,total,live,revise,ite_true] at save all ⊢
    split_ifs at * <;> omega
  · refine ⟨v 0,?_⟩
    change ask x 0 = ask x 2 at eq
    unfold v
    simp only [reserve,List.length_cons,dist_head,eq,total,live,revise,ite_true] at save all ⊢
    split_ifs at * <;> omega
  · refine ⟨v 0,?_⟩
    change ask x 0 = ask x 1 at eq
    unfold v
    simp only [reserve,List.length_cons,dist_head,eq,total,live,revise,ite_true] at save all ⊢
    split_ifs at * <;> omega

theorem preserve {K : Goal} {xs : List Q} {s : Stock} {e : ℕ}
    (ok : block ask K xs s e) (all : live s) (pay : reserve ask xs s ≤ e) :
    ∃ u b, K u b ∧ live u ∧ total s + e ≤ total u + b + xs.length ∧
      e ≤ b + reserve ask xs s := by
  induction xs generalizing s e with
  | nil => exact ⟨s,e,ok,all,le_refl _,Nat.le_add_right _ _⟩
  | cons x xs ih =>
    rw [block] at ok
    rcases hold_step ask x xs all with er|⟨bit,alive,fee,rest⟩
    · obtain ⟨u,b,k,up,t,l⟩ := ih (ok.1 (by omega)) all (by omega)
      rw [List.length_cons]
      exact ⟨u,b,k,up,by omega,by omega⟩
    obtain ⟨u,b,k,up,t,l⟩ := ih (ok.2 bit) alive (rest.trans pay)
    rw [List.length_cons]
    exact ⟨u,b,k,up,by omega,by omega⟩

end MissingReply
