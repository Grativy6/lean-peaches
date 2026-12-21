import LateRead

/- When a future hold is untouched, it stays untouched. When the row
   has vanished, every descendant vanishes on that branch. Only the
   remaining branches have to pay for increased date resolution. -/
noncomputable section
namespace SilentBranch
open GapWord Hidden Pattern Flow Redirect SplitTree LateRead Camera
variable {n k m b : ℕ} {s : Tree} {w : Rates}

theorem held (h : Split n s) {p : Word} (l : p.length=n+1) (t : Word) :
    tree n s w (t++(false::p))=weight w (t++(false::p)) := by
  have g : n+1<(false::p).length := by simp [l]
  rw [stable h _ (by rw [List.length_append];omega),after h g,bias,h.here p (by omega)]
  simp [l]

theorem vanished (h : Split n s) (a : Law w) {p : Word} (l : n+1<p.length)
    (z : weight w p=0) (t : Word) : tree n s w (t++p)=weight w (t++p) := by
  have zero : weight w (t++p)=0 := by
    by_contra ne
    exact (prefix_positive a p t (lt_of_le_of_ne (paid a _) (Ne.symm ne))).ne' z
  rw [stable h _ (by rw [List.length_append];omega),zero,mul_zero]

theorem split_off (u : Word) (l : 2≤u.length) :
    ∃ v : Word, ∃ b e : Bool, u=v++[b,e] := by
  have a : (u.drop (u.length-2)).length=2 := by rw [List.length_drop];omega
  obtain ⟨b,e,t⟩ := Loss.pair a
  exact ⟨u.take (u.length-2),b,e,t ▸ (List.take_append_drop (u.length-2) u).symm⟩

theorem still {v : Word} (t : changes v=0) (p : Word) : last (v++p)=last p := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    cases b
    · exact ih t
    simp [changes] at t

theorem extra (a : Law w) (h : Split n s) (range : n+2≤k)
    (room : m≤b+1 ∨ w k (n+2)=0 ∧ m≤b+2) :
    ∀ u : Word, u.length+n=k → m≤b+changes u ∨ identical u n (tree n s w) w := by
  intro u t
  obtain ⟨v,d,e,rfl⟩ := split_off u (by omega)
  by_cases quiet : d=false
  · subst d
    right
    intro t p l
    rw [List.append_assoc,← List.append_assoc]
    exact held h (p:=e::p) (by rw [List.length_cons,l]) (t++v)
  have change : d=true := Bool.eq_true_of_not_eq_false quiet
  subst d
  have z : changes (v++[true,e])=changes v+changes [e]+1 := by
    rw [Loss.common_count,changes,Nat.add_assoc]
  by_cases r : m≤b+changes (v++[true,e])
  · exact Or.inl r
  have u := room.resolve_left (by omega)
  have size : v.length+2+n=k := by simpa using t
  right
  intro tail p len
  apply vanished h a
  · simp [len];omega
  rw [List.append_assoc,weight,still (v:=v) (by omega)]
  simp only [List.cons_append,List.nil_append,List.length_append,List.length_cons,last,len]
  rw [show v.length+(n+1+1)=k by omega]
  exact u.1

theorem bridge (a : Law w) (h : Split n s) (range : n+2≤k)
    (cam : agreesAfter n b (tree n s w) w)
    (room : m≤b+1 ∨ w k (n+2)=0 ∧ m≤b+2) :
    agreesAfter k m (tree n s w) w :=
  project (by omega) cam (extra a h range room)

end SilentBranch
