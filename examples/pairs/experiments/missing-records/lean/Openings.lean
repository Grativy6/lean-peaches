import Pulse
namespace Suite
open Trust Warning Clock
-- In a legal continuation a transfer to a third name must be fresh.
def continues (n : Nat) (h : List Nat) : List Nat → Prop
  | [] => True
  | z::l => z<n ∧ live true h z ∧ continues n (z::h) l
def legal (n : Nat) (s : Episode) := s.1<n ∧ continues n [s.1] s.2
def permitted (n : Nat) (plan : Plan) := ∀ e∈plan, legal n e

def opened (x y : Nat) : List Nat → List Edge
  | [] => []
  | z::l =>
    if z=y then opened x y l
    else if z=x then opened y z l else (y,z)::opened y z l
def openedBy (s : Episode) := opened s.1 s.1 s.2
def bank (s : Plan) := s.flatMap openedBy
def length (s : Episode) := s.2.length+1
def total : Plan → Nat
  | [] => 0
  | s::S => length s+total S

variable {n x y : Nat} {h l : List Nat}

theorem readable (go : continues n h l) : valid n l := by
  induction l generalizing h with
  | nil => simp [valid]
  | cons z l ih => exact valid_cons go.1 (ih go.2.2)
theorem available {S : Plan} (ok : permitted n S) : ready n S :=
  fun _ u => ⟨(ok _ u).1,readable (ok _ u).2⟩

theorem fresh (v : valid n h) (a : lawful true 2 h)
    (hx : x<n) (hy : y<n) (slotNow : after (listener n keepAll) h=slot n x y)
    {z : Nat} (hz : z<n) (go : live true h z) (zx : z≠x) (zy : z≠y) : z∉h := by
  have exactness : Trust.correct n true (listener n keepAll) :=
    correctListener (fun _ _ _ _ _ _ => rfl)
  apply (exactness h v a z hz go).mp
  rw [slotNow,Trust.table hx hy]
  exact ⟨zx,zy⟩

theorem newNames (v : valid n h) (a : lawful true 2 h)
    (hx : x<n) (hy : y<n) (slotNow : after (listener n keepAll) h=slot n x y)
    (go : continues n h l) :
    let heads := (opened x y l).map Prod.snd
    heads.Nodup ∧ valid n heads ∧ ∀ z∈heads, z∉h := by
  induction l generalizing h x y with
  | nil => simp [opened,valid]
  | cons z l ih =>
    obtain ⟨hz,allowed,next⟩ := go
    have vz := valid_cons hz v
    have az : lawful true 2 (z::h) := ⟨a,allowed⟩
    have trans : after (listener n keepAll) (z::h)=
        if z=y then slot n x y else slot n y z := by
      rw [after,slotNow,turn hx hy]
      simp [keepAll]
    by_cases eq : z=y
    · rw [show opened x y (z::l)=opened x y l by simp [opened,eq]]
      rw [show (if z=y then slot n x y else slot n y z) = slot n x y by simp [eq]] at trans
      obtain ⟨nd,fit,no⟩ := ih vz az hx hy trans next
      exact ⟨nd,fit,fun i t m => no _ t (List.mem_cons_of_mem _ m)⟩
    · simp only [eq,↓reduceIte] at trans
      obtain ⟨nd,fit,no⟩ := ih vz az hy hz trans next
      by_cases back : z=x
      · subst z
        simp only [opened,eq,↓reduceIte]
        exact ⟨nd,fit,fun i t m => no _ t (List.mem_cons_of_mem _ m)⟩
      simp only [opened,eq,back,↓reduceIte,List.map_cons]
      refine ⟨List.nodup_cons.mpr ⟨fun w => no _ w (by simp),nd⟩,valid_cons hz fit,?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with first|later
      · subst i;exact fresh v a hx hy slotNow hz allowed back eq
      · exact fun m => no _ later (List.mem_cons_of_mem _ m)

theorem perRun (s : Episode) (ok : legal n s) : (openedBy s).length≤n-1 := by
  obtain ⟨x,t⟩ := s
  obtain ⟨hx,go⟩ := ok
  change x<n at hx
  obtain ⟨nd,fit,no⟩ := newNames (head_valid hx) (head_safe true x) hx hx rfl go
  have unique := List.nodup_cons.mpr (show x∉(opened x x t).map Prod.snd ∧ _ from
    ⟨fun mem => no _ mem (by simp),nd⟩)
  have labels : x::(opened x x t).map Prod.snd ⊆ List.range n :=
    fun i mem => List.mem_range.mpr (valid_cons hx fit i mem)
  have le := unique.length_le_of_subset labels
  rw [List.length_cons,List.length_map,List.length_range] at le
  exact Nat.le_sub_of_add_le le

theorem distinctCost {S : Plan} (ok : permitted n S) :
    (bank S).length ≤ S.length*(n-1) := by
  induction S with
  | nil => simp [bank]
  | cons s S ih =>
    have a := perRun s (ok _ (by simp))
    have b := ih (fun e he => ok e (List.mem_cons_of_mem _ he))
    change (openedBy s ++ bank S).length ≤ _
    rw [List.length_append,List.length_cons,Nat.succ_mul];omega

-- Each noninitial offer opens an edge, prepares the repeat bit, reveals
-- a prepared switch, or contributes slack. The bit is spent on a reveal.
theorem spend (x y : Nat) (hot : Bool) (l : List Nat) :
    (opened x y l).length + 2*(taps x y hot l).length ≤ l.length + (if hot then 1 else 0) := by
  induction l generalizing x y hot with
  | nil => simp [opened,taps]
  | cons z l ih =>
    by_cases eq : z=y
    · have a := ih x y true
      simp only [opened,taps,eq,↓reduceIte,List.length_cons]
      simp only [↓reduceIte] at a
      omega
    · have a := ih y z false
      simp only [Bool.false_eq_true,↓reduceIte] at a
      by_cases same : z=x
      · subst z;cases hot <;> simp [opened,taps,eq] <;> omega
      · cases hot <;> simp [opened,taps,eq,same] <;> omega

theorem invoice (S : Plan) :
    S.length + (bank S).length + 2*(allTests S).length ≤ total S := by
  induction S with
  | nil => simp [bank,allTests,total]
  | cons s S ih =>
    have a : (openedBy s).length+2*(tested s).length≤s.2.length := by
      simpa [openedBy,tested] using spend s.1 s.1 false s.2
    change (s::S).length+(openedBy s++bank S).length+2*(tested s++allTests S).length ≤ _
    rw [List.length_cons,List.length_append,List.length_append,total,length];omega
end Suite
