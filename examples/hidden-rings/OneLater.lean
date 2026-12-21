import SilentBranch

/- A live word can always be continued through any number of gaps
   with at most one additional change. This is a consequence of
   same-last-date weights, even if many other paths change often. -/
noncomputable section
namespace OneLater
open GapWord Hidden Pattern Flow
variable {w : Rates} {μ : Tree} {p : Word} {k : ℕ}

theorem some_path (a : Law w) (live : 0<weight w p) (d : ℕ) :
    ∃ u : Word, u.length=d ∧ 0<weight w (u++p) := by
  induction d with
  | zero => exact ⟨[],rfl,live⟩
  | succ d ih =>
    obtain ⟨u,l,v⟩ := ih
    rw [cylinder a] at v
    by_cases g : 0<weight w (false::(u++p))
    · exact ⟨false::u,by simp [l],g⟩
    exact ⟨true::u,by simp [l],by rw [List.cons_append];linarith⟩

theorem thin (u p : Word) : ∃ v : Word, v.length=u.length ∧ changes v≤1 ∧
    last (v++p)=last (u++p) := by
  induction u with
  | nil => exact ⟨[],rfl,by decide,rfl⟩
  | cons b u ih =>
    cases b
    · obtain ⟨v,l,t,h⟩ := ih
      exact ⟨false::v,by simp [l],t,h⟩
    let v := List.replicate u.length false
    have z : changes v=0 := (Masks.empty_count _).mpr (by simp [v])
    exact ⟨true::v,by simp [v],by simp [changes,z],by simp [last,v]⟩

theorem one (a : Law w) (live : 0<weight w p) (l : p.length≤k) :
    ∃ u : Word, (u++p).length=k ∧ changes u≤1 ∧ 0<weight w (u++p) := by
  obtain ⟨t,j,g⟩ := some_path a live (k-p.length)
  obtain ⟨u,t0,m,f⟩ := thin t p
  exact ⟨u,by rw [List.length_append,t0,j];omega,m,
    by rw [weight,List.length_append,f,t0,← List.length_append];exact g⟩

theorem none_needed (l : p.length≤k) (v : 0<w k (last p)) :
    ∃ u : Word, (u++p).length=k ∧ changes u=0 ∧ 0<weight w (u++p) := by
  let u := List.replicate (k-p.length) false
  have len : (u++p).length=k := by simp [u,Nat.sub_add_cancel l]
  have z : changes u=0 := (Masks.empty_count _).mpr (by simp [u])
  exact ⟨u,len,z,by rw [weight,len,SilentBranch.still z];exact v⟩

theorem paid_before (h : Shows μ w) (u : Word) (v : 0<μ (u++p)) : 0<μ p := by
  induction u with
  | nil => exact v
  | cons b u ih =>
    apply ih
    rw [h.fork]
    cases b
    · exact add_pos_of_pos_of_nonneg v (h.nonneg _)
    exact add_pos_of_nonneg_of_pos (h.nonneg _) v

end OneLater
