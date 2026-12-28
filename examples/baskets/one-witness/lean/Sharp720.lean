import Floor720
import Mathlib.Data.List.Permutation
namespace Sharp720
open ManyChoices Floor720 Exchange FivePoints SixSamples
set_option maxHeartbeats 4600000

theorem essential_law {X : Type} {w : List X}
    (h : ∀ l x r, w = l ++ x::r → x ∉ l++r) : w.Nodup := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    refine List.nodup_cons.mpr ⟨h [] x xs rfl, ih ?_⟩
    intro l y r e m
    exact h (x::l) y r (by simp [e]) (List.mem_cons_of_mem _ m)

theorem five_list (w : List Point) (h : w.length=5) :
    ∃ q : Curve, ¬Vanishes q ∧ ∀ p ∈ w, atP q p=0 := by
  rcases w with _|⟨a,w⟩
  · simp at h
  rcases w with _|⟨b,w⟩
  · simp at h
  rcases w with _|⟨c,w⟩
  · simp at h
  rcases w with _|⟨d,w⟩
  · simp at h
  rcases w with _|⟨e,_|⟨_,_⟩⟩ <;> simp at h
  obtain ⟨p,nz,values⟩ := five_law a b c d e
  exact ⟨p,nz,by simpa using values⟩

theorem no_repeat (w : List Point) (h : w.length=6) (miss : NoFit w) : w.Nodup := by
  apply essential_law
  intro l x r e mem
  subst w
  have k : (l++r).length=5 := by simp at h ⊢;omega
  obtain ⟨q,nz,ok⟩ := five_list _ k
  apply nz
  apply miss q
  intro z t
  simp only [List.mem_append,List.mem_cons] at t
  rcases t with a|rfl|a
  · exact ok _ (List.mem_append.mpr (.inl a))
  · exact ok _ mem
  · exact ok _ (List.mem_append.mpr (.inr a))

theorem samples_used (w : List Point) (s : List (Point → Prop)) (pts : List Point)
    (hs : ∀ f∈s, ∀ x, f x → x∈pts)
    (h : List.Forall₂ (fun f x => f x) s w) : w ⊆ pts := by
  induction h with
  | nil => simp
  | @cons f x fs xs a _ ih =>
    intro z u
    rcases List.mem_cons.mp u with rfl|m
    · exact hs f (by simp) _ a
    · exact ih (fun g k => hs g (List.mem_cons_of_mem _ k)) m

theorem upper_law (slots : List (Point → Prop)) (pts : List Point) (n : Nat)
    (size : slots.length=6) (k : pts.length=6)
    (hs : ∀ s∈slots, ∀ x, s x → x∈pts) (g : Many n (Win slots)) : n ≤ 720 := by
  obtain ⟨ws,nd,length0,win⟩ := g
  have sub : ws ⊆ pts.permutations := by
    intro w m
    obtain ⟨rel,miss⟩ := win w m
    have hw : w.length=6 := rel.length_eq.symm.trans size
    exact List.mem_permutations.mpr (((no_repeat w hw miss).subperm
       (samples_used w slots pts hs rel)).perm_of_length_le (by omega))
  have bound := nd.length_le_of_subset sub
  rw [List.length_permutations,k,length0] at bound
  exact bound

theorem sharp_law (s : Point → Prop) (s0 : Stencil s) :
    Many 720 (Win [s,s,s,s,s,s]) ∧
    ∀ n, Many n (Win [s,s,s,s,s,s]) → n ≤ 720 := by
  constructor
  · apply lower_law _ rfl
    intro z m
    simp at m;subst z;exact s0
  · obtain ⟨p,h,_,same⟩ := s0
    intro n g
    refine upper_law _ [p,xp p h,xm p h,yp p h,ym p h,diag p h] n rfl rfl ?_ g
    intro f u x v
    simp at u
    subst f
    simpa [Sample] using (same x).mp v
end Sharp720
