import Fixed

/- With exactly two labels, the next shared label is determined by
   the previous one. The initial orientation still has to fit. -/
namespace Two
open Shared Blocks Fixed
variable {n N : Nat}

theorem unit_step {s : Nat → Fin 2} (g : Turns.legal s n) {t} (p : t+1<n) :
    start s (t+2) = start s (t+1)+1 := by
  have prev : periodic (k:=2) (by decide) (start s (t+1)) = s t := tag_at _ _ _
  have a := congrArg Fin.val prev
  have b : (s t).val ≠ (s (t+1)).val := fun e => g t p (Fin.ext e)
  have next : periodic (k:=2) (by decide) (start s (t+1)+1) = s (t+1) := by
    apply Fin.ext
    simp only [periodic] at a ⊢
    omega
  exact stays (by decide) next

theorem bound {s : Nat → Fin 2} (g : Turns.legal s n) {t} (l : t≤n) :
    start s t ≤ t+1 := by
  induction t with
  | zero => simp [start]
  | succ t ih =>
    cases t with
    | zero => exact estimate s 1
    | succ t =>
      rw [unit_step g (by omega)]
      have v := ih (by omega)
      omega

theorem works (n : Nat) : serves (periodic (k:=2) (by decide)) n (n+3) := by
  intro s p
  refine ⟨layout (by decide) p,fun t _ => label _ s n t,fun _ _ => rfl,?_⟩
  intro t l a
  change slot s n t a < n+3
  rw [slot]
  split
  · rename_i h
    have e := bound p (t:=t+1) (by omega)
    omega
  have u := bound p l
  have v := (interval (start s t) a).2
  omega

def avoid (x : Fin 2) (t : Nat) := if t%2=0 then Counts.other (by decide) x else x

theorem turns (x : Fin 2) (n : Nat) : Turns.legal (avoid x) n := by
  intro t _
  unfold avoid
  have e := Counts.changes (by decide) x
  split <;> split
  · omega
  · exact e
  · exact e.symm
  omega

theorem needed (pos : 0<n) {tag : Nat → Fin 2} (h : serves tag n N) : n+3 ≤ N := by
  obtain ⟨B,r,u,m⟩ := h (avoid (tag 1)) (turns _ _)
  have first : 2 ≤ B.site 0 (B.edge 0) := by
    have a := Gap.height B pos (fun _ => Nat.zero_le _)
    have ne : B.site 0 (B.edge 0) ≠ 1 := by
      intro z
      have g := r 0 (by omega) (B.edge 0)
      rw [z,u 0 pos] at g
      exact Counts.changes (by decide) (tag 1) g.symm
    omega
  have stage : ∀ t, t<n → t+2 ≤ B.site t (B.edge t) := by
    intro t
    induction t with
    | zero => exact fun _ => first
    | succ t ih =>
      intro l
      have := ih (by omega)
      have e := Gap.room B (t:=t) l
      omega
  have last := stage (n-1) (by omega)
  have l : ∀ a, n+1 ≤ B.site n a := by
    intro a
    have v := B.bottom (n-1) (by omega) a
    rw [show n-1+1=n by omega] at v
    omega
  have := last_block (B:=B) (by decide) l (m _ (by omega))
  omega

theorem exact_size (n N : Nat) :
    (∃ tag : Nat → Fin 2, serves tag n N) ↔ (if n=0 then 2 else n+3) ≤ N := by
  by_cases e : n=0
  · subst n
    exact ⟨fun ⟨_,h⟩ => no_join (by decide) h,fun p =>
      ⟨periodic (by decide),longer (sufficient (by decide) 0) p⟩⟩
  rw [ite_eq_right e]
  exact ⟨fun ⟨_,h⟩ => needed (by omega) h,fun p => ⟨_,longer (works n) p⟩⟩

end Two
