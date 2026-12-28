import Weave
namespace Suite

def evenPlan (k : Nat) : Plan :=
  (List.range k).map fun i => walk (2*k-1) (zig k i)
def oddPlan (k : Nat) : Plan :=
  walk k (seam k) :: (List.range k).map fun i => walk (2*k) (loop k i)
def schedule (n : Nat) := if n%2=0 then evenPlan (n/2) else oddPlan (n/2)

def sharp (n : Nat) (S : Plan) :=
  permitted n S ∧ covers n S ∧ S.length=needed n ∧ total S=bill n

variable {n m k i j : Nat} {S : Plan} {f : Path}
theorem located (valid : simple n m f) (mem : walk m f∈S) (a : adjacent m i j f) :
    seen i j (allTests S) := by
  obtain ⟨t,ht,eq⟩ := a
  have both := liftEdge mem (edgeOf valid ht)
  rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact both
  · exact flip both

theorem allOrders (hit : ∀ i j, i<j → j<n → seen i j (allTests S)) : covers n S := by
  intro x y hx hy ne
  by_cases lt : x<y
  · exact (hit x y lt hy).1
  · exact (hit y x (by omega) hx).2

theorem evenCost (k : Nat) :
    k*(5*(2*k-1)+1)=bill (2*k) := by
  unfold bill needed
  have a : k*(5*(2*k-1))=5*(k*(2*k-1)) := by
    rw [←Nat.mul_assoc,Nat.mul_comm k 5,Nat.mul_assoc]
  rw [Nat.mul_add,a,Nat.mul_assoc 2 k]
  omega

theorem oddCost (k : Nat) :
    (5*k+1)+k*(5*(2*k)+1)=bill (2*k+1) := by
  unfold bill needed
  have a : k*(5*(2*k))=5*(2*(k*k)) := by
    rw [←Nat.mul_assoc,Nat.mul_comm k 5,Nat.mul_assoc,
        ←Nat.mul_assoc k 2,Nat.mul_comm k 2,Nat.mul_assoc 2]
  have b : (2*k+1)*(2*k+1-1)=2*(2*(k*k))+2*k := by
    rw [Nat.add_sub_cancel,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,
        ←Nat.mul_assoc k 2,Nat.mul_comm k 2,Nat.mul_assoc 2 k k]
  rw [Nat.mul_add k,a,b];omega

theorem evenSharp (k : Nat) : sharp (2*k) (evenPlan k) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro s hs
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
    exact legalWalk (zigFit (List.mem_range.mp hi))
  · apply allOrders
    intro u v lt hi
    obtain ⟨i,li,e⟩ := locate lt hi
    exact located (zigFit li) (List.mem_map.mpr ⟨i,List.mem_range.mpr li,rfl⟩) e
  · simp [evenPlan,needed];omega
  · exact (times k (zig k) (2*k-1)).trans (evenCost k)

theorem oddSharp (k : Nat) (pos : 0<k) : sharp (2*k+1) (oddPlan k) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro s hs
    rcases List.mem_cons.mp hs with rfl|mem
    · exact legalWalk (seamFit pos)
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
      exact legalWalk (loopFit (List.mem_range.mp hi))
  · apply allOrders
    intro u v lt hi
    rcases oddLocate lt hi with tail|⟨i,li,e⟩
    · exact located (seamFit pos) (List.mem_cons.mpr (Or.inl rfl)) tail
    · exact located (loopFit li)
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,List.mem_range.mpr li,rfl⟩)) e
  · simp [oddPlan,needed];omega
  · unfold oddPlan
    rw [total,sizeWalk,times]
    exact oddCost k

theorem designed (n : Nat) (size : 2≤n) : sharp n (schedule n) := by
  unfold schedule
  split
  · have h := evenSharp (n/2)
    rwa [show 2*(n/2)=n by omega] at h
  · have h := oddSharp (n/2) (by omega)
    rwa [show 2*(n/2)+1=n by omega] at h

def possible (n episodes offers : Nat) :=
  ∃ S, permitted n S ∧ learns n S ∧ S.length≤episodes ∧ total S≤offers
def detectable (n episodes offers : Nat) :=
  ∃ S, permitted n S ∧ detects n S ∧ S.length≤episodes ∧ total S≤offers

theorem price (n episodes offers : Nat) (size : 2≤n) :
    possible n episodes offers ↔ needed n≤episodes ∧ bill n≤offers := by
  constructor
  · rintro ⟨s,ok,unique,r,t⟩
    have := lower size ok ((complete s (available ok)).1.mp unique)
    omega
  · rintro ⟨r,t⟩
    obtain ⟨ok,cover,l,e⟩ := designed n size
    exact ⟨_,ok,(complete _ (available ok)).1.mpr cover,by omega,by omega⟩

theorem samePrice (n episodes offers : Nat) :
    detectable n episodes offers ↔ possible n episodes offers := by
  constructor
  · rintro ⟨s,ok,u,r,t⟩
    obtain ⟨l,d⟩ := complete _ (available ok)
    exact ⟨s,ok,l.mpr (d.mp u),r,t⟩
  · rintro ⟨s,ok,u,r,t⟩
    exact ⟨s,ok,fun p => u p Trust.keepAll,r,t⟩
end Suite
