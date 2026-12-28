import Weave

namespace Echo
open Dial Fence Shell Sector Direction Sieve Race Horizon Shift Weave
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {n m i j k a b c d p q u v x y r s h : Int}

def orbit (n : Nat) : Int := ((4:Nat)^n : Nat)
def Axial (n : Int) := live n ∧ ∀ a b,Rep n a b → b=0
theorem positive (n : Nat) : 0<orbit n :=
  Int.ofNat_lt.mpr (Nat.pow_pos (by decide : 0<4))
theorem grows {i j : Nat} (h : i<j) : orbit i < orbit j :=
  Int.ofNat_lt.mpr (Nat.pow_lt_pow_right (by decide) h)
theorem next (n : Nat) : orbit (n+1)=4*orbit n := by
  unfold orbit;rw [Nat.pow_succ,Nat.mul_comm,Int.natCast_mul];rfl
theorem parity (t : norm a b=4*n) : a%2=0 ∧ b%2=0 := by
  have u : norm a b%2=0 := by omega
  unfold norm at u
  rw [Int.add_emod,Int.add_emod (a*a) (a*b),Int.mul_emod a a,Int.mul_emod a b,Int.mul_emod b b] at u
  have e : a%2=0 ∨ a%2=1 := by omega
  have f : b%2=0 ∨ b%2=1 := by omega
  rcases e with e|e <;> rcases f with f|f <;> simp [e,f] at u ⊢

theorem half (t : Rep (4*n) a b) : Rep n (a/2) (b/2) ∧ a=2*(a/2) ∧ b=2*(b/2) := by
  obtain ⟨g,v,h⟩ := t
  have e := parity h
  have y : a=2*(a/2) := by omega
  have z : b=2*(b/2) := by omega
  have s := Direction.scale 2 (a/2) (b/2)
  rw [←y,←z] at s
  exact ⟨⟨by omega,by omega,by omega⟩,y,z⟩

theorem stable (t : Axial n) : Axial (4*n) := by
  constructor
  · obtain ⟨a,b,g⟩ := t.1
    refine ⟨2*a,2*b,?_⟩
    rw [Direction.scale,g];omega
  intro a b h
  obtain ⟨p,_,e⟩ := half h
  rw [t.2 _ _ p] at e;omega
theorem base : Axial 1 := by
  refine ⟨⟨1,0,by decide⟩,?_⟩
  intro a b r
  obtain ⟨u,v,w⟩ := r
  by_cases c : b=0
  · exact c
  have := Int.mul_pos u u;have := Int.mul_pos u (show 0<b by omega)
  have := Int.mul_nonneg v v;unfold norm at w;omega
theorem aligned (n : Nat) : Axial (orbit n) := by
  induction n with
  | zero => exact base
  | succ n ih => rw [next];exact stable ih
theorem covers_all (i j : Nat) : covers (orbit i) (orbit j) := by
  intro a b u
  obtain ⟨c,d,v⟩ := wedge (positive j) (aligned j).1
  exact ⟨c,d,v,by rw [(aligned i).2 _ _ u,(aligned j).2 _ _ v];simp⟩
theorem identical (i j : Nat) : profile (orbit i) (orbit j) :=
  ⟨(aligned i).1,covers_all i j,covers_all j i⟩

variable {l : List Nat}
theorem repeat_label (lab : Nat → Nat) (d : l.Nodup)
    (rich : ¬(l.map lab).Nodup) : ∃ i∈l,∃ j∈l,i<j ∧ lab i=lab j := by
  induction l with
  | nil => simp at rich
  | cons t xs ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp d
    rw [List.map_cons,List.nodup_cons] at rich
    by_cases a : lab t∈xs.map lab
    · obtain ⟨j,h,g⟩ := List.mem_map.mp a
      have x : j≠t := by rintro rfl;contradiction
      by_cases m : t<j
      · exact ⟨t,List.mem_cons_self,j,List.mem_cons_of_mem _ h,m,g.symm⟩
      exact ⟨j,List.mem_cons_of_mem _ h,t,List.mem_cons_self,by omega,g⟩
    obtain ⟨i,g,j,h,p⟩ := ih v (fun y => rich ⟨a,y⟩)
    exact ⟨i,List.mem_cons_of_mem _ g,j,List.mem_cons_of_mem _ h,p⟩
theorem unavoidable (lab : Int → Nat) (codes : List Nat) (h : ∀ k,lab (orbit k)∈codes) :
    ∃ i j,0<i ∧ i<j ∧ profile i j ∧ lab i=lab j := by
  let l := List.range (codes.length+1)
  let f := fun k => lab (orbit k)
  have q : ¬(l.map f).Nodup := by
    intro a
    have b : l.map f ⊆ codes := by
      intro t u;obtain ⟨k,_,rfl⟩ := List.mem_map.mp u;exact h k
    have e := a.length_le_of_subset b;simp [l] at e;omega
  obtain ⟨i,_,j,_,v,r⟩ := repeat_label f (l:=l) List.nodup_range q
  exact ⟨_,_,positive i,grows v,identical i j,r⟩
end Echo
