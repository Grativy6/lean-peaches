import CommonCut

/- In a changed pair of histories, later cameras either have enough
   common changes to fill their extra slots, or the branch could
   not have changed in the first place. -/
noncomputable section
namespace CommonFuture
open Pattern Hidden GapWord Calendar WindowPeriod Actual Coalition
open CommonCut SplitTree Redirect TwoEnds
variable {n k D m : ℕ} {w : Rates} {s : Tree} {p q : Word}

theorem active (h : Split n s) (t : p.length=n) (u : Word)
    (z : tree n s w (u++p) ≠ weight w (u++p)) : s p≠0 := by
  intro g
  have e : bias n s (u++p)=0 := by
    clear z
    induction u with
    | nil => exact before h p t.le
    | cons b u ih =>
      have v : s (u++p)=0 := by
        by_cases eq : u=[]
        · subst u;exact g
        have a := List.length_pos_of_ne_nil eq
        exact h.here _ (by rw [List.length_append,t];omega)
      simp [bias,ih,v]
  apply z
  rw [tree,e,zero_mul,add_zero]

theorem room_for_dates (a : present w (n+1) D) (comp : ¬Nat.Prime (n+2)) (l : n<k)
    (cam : solo n w D k m) (pos : 0<m) (h : Split n s)
    (u : Word) (r : u.length+n=k) :
    m≤slots n+changes u ∨ LateRead.identical u n (tree n s w) w := by
  rcases eq_or_lt_of_le (show n+1≤k by omega) with e|v
  · rw [← e] at cam
    have z := (Arrival.before_last a comp pos).mp cam
    exact Or.inl (by unfold slots;omega)
  have g := ((Arrival.after_last a comp (by omega : n+2≤k)).mp cam).2
  refine SilentBranch.extra a.1 h (by omega : n+2≤k) ?_ u r
  unfold slots
  rcases g with j|⟨q,j⟩
  · exact Or.inl (by omega)
  exact Or.inr ⟨q,by omega⟩

theorem later (a : present w (n+1) D) (comp : ¬Nat.Prime (n+2))
    (h : Split n s) (u : Word) (t : p.length=n) (v : q.length=n)
    (eq : record (slots n) (n-n) p=record (slots n) (n-n) q)
    (z : tree n s w (u++p) ≠ weight w (u++p))
    (cam : solo n w D k m) (pos : 0<m) (l : n<k) (arrived : k≤u.length+n) :
    record m (u.length+n-k) (u++p)=record m (u.length+n-k) (u++q) := by
  let i := u.length+n-k
  have enough : i≤u.length := by unfold i;omega
  have sz : (u.drop i).length+n=k := by rw [List.length_drop];unfold i;omega
  have j : m≤slots n+changes (u.drop i) := by
    apply (room_for_dates a comp l cam pos h _ sz).resolve_right
    intro no
    have u0 := no (u.take i) p t
    rw [← List.append_assoc,List.take_append_drop] at u0
    exact z u0
  rw [records,Nat.sub_self,List.drop_zero,List.drop_zero] at eq
  have g := more (t.trans v.symm) eq.2 (u.drop i) j
  rw [records,List.take_append_of_le_length enough,List.take_append_of_le_length enough,
    List.drop_append_of_le_length enough,List.drop_append_of_le_length enough]
  exact ⟨rfl,g⟩

theorem together (a : present w (n+1) D) (comp : ¬Nat.Prime (n+2))
    (l : cut n≤n) (g : late (n+2) (cut n)) (odd : (n+2)%2=1)
    {d : Watch.Tag} (x : p∈Watch.block n (cut n) d) (y : q∈Watch.block n (cut n) d)
    (u : Word) (z : tree n (WindowDeal.transfer l g odd) w (u++p) ≠ weight w (u++p)) :
    Coalition.same (solo n w D) (u.length+n) (u++p) (u++q) := by
  have t := (Watch.inside.mp x).1
  have v := (Watch.inside.mp y).1
  have h := WindowDeal.sound l g odd
  have r := active h t u z
  intro k m cam pos arrived
  rcases le_or_gt k n with le|lt
  · exact prepend le u (parent a comp l g odd x r y le cam pos)
  obtain ⟨p₀,c₀⟩ := now a comp odd
  exact later a comp h u t v (parent a comp l g odd x r y le_rfl c₀ p₀)
    z cam pos lt arrived

end CommonFuture
