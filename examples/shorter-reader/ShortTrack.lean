import PairOrder
namespace ShortTrack
open PairOrder

def mark (p : Nat) : A :=
  let x := (p-16)%49
  let a := if p<16 then p+1 else if x<34 then x%17 else x-33
  ⟨a%17,by omega⟩

def low (i : Nat) (a : A) := 16+49*i+a.val
def high (i : Nat) (a : A) := 33+49*i+a.val
def bridge (i : Nat) (a : A) :=
  49+49*i+(if a.val=16 then 0 else if a.val=0 then 16 else a.val)
def initial (a : A) := if a.val=0 then 16 else a.val-1

theorem labels (i : Nat) (a : A) :
    mark (low i a)=a ∧ mark (high i a)=a ∧ mark (bridge i a)=a ∧ mark (initial a)=a := by
  have z := a.isLt
  have h : ∀ x, x<49 → (16+49*i+x-16)%49=x := by
    intro x p
    rw [show 16+49*i+x-16=49*i+x by omega,Nat.mul_comm]
    simp [Nat.add_mod,Nat.mod_eq_of_lt p]
  have l := h a.val (by omega)
  have r : (33+49*i+a.val-16)%49=17+a.val := by
    rw [show 33+49*i+a.val=16+49*i+(17+a.val) by omega]
    exact h _ (by omega)
  have tags : ∀ p, 16≤p → (p-16)%49 < 34 → (mark p).val=((p-16)%49)%17 := by
    intro p g u
    simp [mark,Nat.not_lt_of_ge g,u]
  refine ⟨Fin.ext ?_,Fin.ext ?_,Fin.ext ?_,Fin.ext ?_⟩
  · unfold low
    rw [tags _ (by omega) (by omega),l,Nat.mod_eq_of_lt z]
  · unfold high
    rw [tags _ (by omega) (by omega),r]
    simp [Nat.mod_eq_of_lt z]
  · unfold bridge
    split
    · rename_i e
      have q : (49+49*i+0-16)%49=33 := by
        rw [show 49+49*i+0=16+49*i+33 by omega]
        exact h _ (by decide)
      rw [tags _ (by omega) (by omega),q,e]
    · split
      · rename_i e
        have q : 49+49*i+16=low (i+1) ⟨0,by decide⟩ := by unfold low;simp;omega
        rw [q]
        change (mark (low (i+1) ⟨0,by decide⟩)).val=a.val
        unfold low
        rw [tags _ (by omega) (by simp [Nat.mul_comm]),e]
        simp [Nat.mul_comm]
      · have q : (49+49*i+a.val-16)%49=33+a.val := by
          rw [show 49+49*i+a.val=16+49*i+(33+a.val) by omega]
          exact h _ (by omega)
        simp only [mark]
        rw [ite_eq_right (by omega),q,ite_eq_right (by omega)]
        omega
  · unfold initial
    split
    · rename_i e
      rw [e]
      rfl
    simp only [mark]
    rw [ite_eq_left (by omega)]
    omega

def edge (s : Nat → A) (t : Nat) :=
  if t%2=0 then low (t/2) (s t) else high (t/2) (s t)

def slot (s : Nat → A) (t : Nat) (a : A) :=
  if t<16 ∧ a=s t then edge s t
  else if 0<t ∧ a=s (t-1) then edge s (t-1)
  else if t=0 then initial a
  else if t%2=0 then bridge ((t-1)/2) a
  else if (s (t-1)).val ≤ a.val then low (t/2) a else high (t/2) a

theorem read (s : Nat → A) (t : Nat) (a : A) : mark (slot s t a)=a := by
  have e : ∀ i, mark (edge s i)=s i := by
    intro i
    obtain ⟨l,h,_⟩ := labels (i/2) (s i)
    unfold edge
    split <;> assumption
  unfold slot
  split
  · rename_i h
    exact (e t).trans h.2.symm
  split
  · rename_i h
    exact (e _).trans h.2.symm
  split
  · exact (labels 0 a).2.2.2
  split
  · exact (labels _ a).2.2.1
  split
  · exact (labels _ a).1
  exact (labels _ a).2.1

theorem spread {s : Nat → A} (h : zig s) {t} (l : t<16) (p : t%2≠0) :
    (s (t-1)).val<(s t).val := by
  have v := h (t/2) (by omega)
  rw [show 2*(t/2)=t-1 by omega,show t-1+1=t by omega] at v
  exact v

theorem top {s : Nat → A} (h : zig s) (t) (l : t<16) (a : A) :
    slot s t a ≤ edge s t := by
  have z := a.isLt
  have u := (s (t-1)).isLt
  unfold slot
  split
  · exact Nat.le_refl _
  split
  · rename_i e
    unfold edge low high
    split <;> (try split) <;> omega
  split
  · unfold initial edge low high
    split <;> (try split) <;> omega
  split
  · unfold bridge edge low high
    split <;> (try split) <;> (try split) <;> omega
  · rename_i e
    have := spread h l e
    unfold edge low high
    split <;> (try split) <;> omega

theorem bottom {s : Nat → A} (t) (l : t<16) (a : A) :
    edge s t ≤ slot s (t+1) a := by
  have z := (s t).isLt
  unfold slot
  rw [Nat.add_sub_cancel]
  split
  · unfold edge low high
    split <;> (try split) <;> omega
  split
  · exact Nat.le_refl _
  rw [ite_eq_right (by omega)]
  split
  · unfold bridge edge low high
    split <;> (try split) <;> (try split) <;> omega
  · unfold edge low high
    split <;> (try split) <;> omega

theorem bounded (s : Nat → A) (t) (l : t≤16) (a : A) :
    slot s t a < 409 := by
  have q := a.isLt
  have e : ∀ i, i<16 → edge s i < 409 := by
    intro i p
    have g := (s i).isLt
    unfold edge low high
    split <;> omega
  unfold slot
  split
  · rename_i h
    exact e _ h.1
  split
  · exact e _ (by omega)
  split
  · unfold initial;split <;> omega
  split
  · unfold bridge;split <;> (try split) <;> omega
  unfold low high
  split <;> omega

def layout {s : Nat → A} (p : Turns.legal s 16) (h : zig s) : Blocks.Layout 17 16 where
  site := slot s
  edge := s
  unique t _ a b e := (read s t a).symm.trans ((congrArg mark e).trans (read s t b))
  top t l a := by
    have eq : slot s t (s t)=edge s t := ite_eq_left ⟨l,rfl⟩
    rw [eq]
    exact top h t l a
  bottom t l a := by
    have eq : slot s t (s t)=edge s t := ite_eq_left ⟨l,rfl⟩
    rw [eq]
    exact bottom t l a
  contact t l := by
    have eq : slot s t (s t)=edge s t := ite_eq_left ⟨l,rfl⟩
    rw [eq,slot,Nat.add_sub_cancel,ite_eq_right (fun g => p t g.1 g.2),ite_eq_left ⟨by omega,rfl⟩]

theorem sufficient : Rotation.supports mark 16 409 := by
  intro c p
  obtain ⟨s,g,h,total⟩ := arrange p
  let B := layout g h
  refine ⟨Print.device B,(Print.budget _ _).mpr total,?_,?_⟩
  · intro a z q
    obtain ⟨t,l,e⟩ := (Blocks.contains _ _ (Nat.le_refl _) _).mp (Print.visible B q)
    rw [← e]
    exact bounded s t l a
  exact fun _ _ q => Shared.decoded (B:=B) (fun t _ => read s t) q

end ShortTrack
