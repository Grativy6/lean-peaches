import ManyChoices
import SixthPoint
namespace Floor720
open SixSamples Exchange ManyChoices
set_option maxHeartbeats 2500000
noncomputable section

def FullSet (w : List Point) :=
  ∃ a b c d e f, Basis a b c d e f ∧ List.Perm [a,b,c,d,e,f] w
def Stencil (s : Point → Prop) := ∃ p h, 0<h ∧ ∀ x, s x ↔ Sample p h x
def NoFit (w : List Point) :=
  ∀ q : Curve, (∀ x ∈ w, atP q x = 0) → Vanishes q
def Win (slots : List (Point → Prop)) (w : List Point) :=
  List.Forall₂ (fun s x => s x) slots w ∧ NoFit w

theorem symmetric_law : SymmetricRows FullSet := by
  rintro _ _ p ⟨a,b,c,d,e,f,h,g⟩
  exact ⟨a,b,c,d,e,f,h,g.trans p⟩

theorem distinct_law : DistinctRows FullSet := by
  rintro _ ⟨a,b,c,d,e,f,h,g⟩
  obtain ⟨w,i,j,k,l,m,n⟩ := h.1 0 1 2 3 4 5
  apply g.nodup_iff.mp
  apply List.Nodup.of_map (atP w)
  norm_num [i,j,k,l,m,n]

theorem nofit_law {xs : List Point} (g : FullSet xs) : NoFit xs := by
  obtain ⟨a,b,c,d,e,f,h,p⟩ := g
  intro q z
  apply h.2 q
  unfold Values
  have m : ∀ x ∈ [a,b,c,d,e,f], atP q x = 0 := fun x hx => z x (p.mem_iff.mp hx)
  simpa using m

theorem front_law {x : Point} {xs : List Point} (g : FullSet (x::xs)) :
    ∃ a b c d e, Basis x a b c d e ∧ List.Perm [a,b,c,d,e] xs := by
  obtain ⟨a,b,c,d,e,f,h0,p0⟩ := g
  have r := p0.mem_iff.mpr (List.mem_cons_self (a:=x) (l:=xs))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at r
  have roll {z : Point} {l : List Point} (p : List.Perm (z::l) (x::xs)) : List.Perm (l++[z]) (x::xs) :=
    List.perm_append_comm.trans p
  have h1 := rotate_law _ _ _ _ _ _ h0
  have p1 := roll p0
  simp only [List.cons_append,List.nil_append] at p1
  have h2 := rotate_law _ _ _ _ _ _ h1
  have p2 := roll p1
  simp only [List.cons_append,List.nil_append] at p2
  have h3 := rotate_law _ _ _ _ _ _ h2
  have p3 := roll p2
  simp only [List.cons_append,List.nil_append] at p3
  have h4 := rotate_law _ _ _ _ _ _ h3
  have p4 := roll p3
  simp only [List.cons_append,List.nil_append] at p4
  have h5 := rotate_law _ _ _ _ _ _ h4
  have p5 := roll p4
  simp only [List.cons_append,List.nil_append] at p5
  rcases r with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,_,_,_,h0,p0.cons_inv⟩
  · exact ⟨_,_,_,_,_,h1,p1.cons_inv⟩
  · exact ⟨_,_,_,_,_,h2,p2.cons_inv⟩
  · exact ⟨_,_,_,_,_,h3,p3.cons_inv⟩
  · exact ⟨_,_,_,_,_,h4,p4.cons_inv⟩
  · exact ⟨_,_,_,_,_,h5,p5.cons_inv⟩

theorem replace_law {S : Point → Prop} (s : Stencil S) : Replaceable FullSet S := by
  obtain ⟨p,h,pos,inc⟩ := s
  intro x xs full
  obtain ⟨a,b,c,d,e,g,rel⟩ := front_law full
  obtain ⟨z,mem,t⟩ := exchange_law g p h pos
  exact ⟨z,(inc z).mpr mem,a,b,c,d,e,z,t,rel.append_right [z]⟩

theorem lower_law (slots : List (Point → Prop)) (length : slots.length=6)
    (hs : ∀ S∈slots, Stencil S) : Many 720 (Win slots) := by
  let start : List Point := [(0,0),(1,0),(-1,0),(0,1),(0,-1),(1,1)]
  have h : FullSet (start++[]) := ⟨_,_,_,_,_,_,initial_law,.refl _⟩
  have g := factorial_law symmetric_law distinct_law slots (fun s e => replace_law (hs s e)) start [] (by rw [length];rfl) h
  have count : Nat.factorial slots.length = 720 := by rw [length];decide
  rw [count] at g
  exact many_law g (fun w t => ⟨t.1,nofit_law t.2⟩)
end
end Floor720
