import Position
import Shortest
namespace Parcel
open RunNames LineItems Shortest

def allTickets := allLists Nat
def ticket (t : Nat) (xs : List Nat) : View := fun i => xs.getD i t
def conflict (t n : Nat) (d : Menu) (xs : List Nat) :=
  ∀ i, i<n → ∃ x ∈ xs, x<t ∧ Miss d i x
def inOrder : View := fun i => i
def triangle : Menu := fun i j => decide (j<3 ∧ j+i≠2)
def plate := conflict 4 3 (Demo 2)
def welded := conflict 4 3 triangle
def brief := conflict 3 2 TwoQuotes

def ReviewLaw : Prop :=
allN (fun t => allN (fun n => allMenu (fun d => allTickets (fun xs =>
  iffP (conflict t n d xs) (deny (someN (fun i => both (ltN i n)
    (FitsView t (width xs) d (ticket t xs) i))))))))

def MinimumLaw : Prop :=
allN (fun t => allN (fun n => allN (fun k => allMenu (fun d => allMap (fun w =>
  implies (Minimum t n (successor k) d w) (Price (conflict t n d) (successor k)))))))

def InvoiceLaw : Prop :=
allN (fun t => allN (fun n => allN (fun k => allMenu (fun d => allMap (fun w =>
  implies (Minimum t n (successor k) d w) (allN (fun m => allN (fun b =>
    iffP (possible (conflict t n d) (conflict t n d) m (power b))
       (leN (Spaces m (successor k) (successor k)) (power b))))))))))

def DedicatedLaw : Prop :=
allN (fun k => allN (fun t => implies (ltN k t)
  (Minimum t (successor k) (successor k) (Demo k) inOrder)))

def TriangleLaw : Prop :=
Minimum four three two triangle inOrder

def WorkshopLaw : Prop :=
both (Price plate three) (both (Price welded two) (Price brief one))

def BuyerLaw : Prop :=
allN (fun m => allN (fun s => iffP (possible plate welded m s)
  (leN (Spaces m three two) s)))

def MistakeLaw : Prop :=
both (Essential three two two TwoQuotes Long)
  (both (possible brief brief three three) (deny (possible brief brief three two)))

theorem seen_ticket (t n : Nat) (d : Menu) (xs : List Nat) :
    conflict t n d xs ↔ Exposes t n xs.length d (ticket t xs) := by
  constructor
  · intro h i le
    obtain ⟨x,mem,lim,bad⟩ := h i le
    obtain ⟨a,ok,eq⟩ := List.mem_iff_getElem.mp mem
    have go : ticket t xs a=x := by
      simp [ticket,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ok,eq]
    exact ⟨a,ok,go.symm ▸ lim,go.symm ▸ bad⟩
  · intro h i le
    obtain ⟨a,ok,lim,bad⟩ := h i le
    refine ⟨ticket t xs a,?_,lim,bad⟩
    change a<xs.length at ok
    simp only [ticket,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ok,Option.getD_some]
    exact List.getElem_mem ok

theorem review_law : ReviewLaw := by
  intro t n d xs
  exact (seen_ticket t n d xs).trans (LineItems.view_law t n xs.length d _).symm

theorem minimum_law : MinimumLaw := by
  intro t n k d w h
  let r := List.ofFn (fun x : Fin (k+1) => w x.val)
  refine ⟨Nat.zero_lt_succ _,fun xs ok => h.2 xs.length _ ((seen_ticket _ _ _ _).mp ok),
    ⟨t,?_⟩,r,List.length_ofFn,?_⟩
  · intro xs ys includeRows ok i le
    obtain ⟨x,member,inRange,bad⟩ := ok i le
    rcases includeRows x member with eq|good
    · exact (Nat.ne_of_lt inRange eq).elim
    · exact ⟨x,good,inRange,bad⟩
  · intro i le
    obtain ⟨a,lim,hit,bad⟩ := h.1 i le
    exact ⟨w a,List.mem_ofFn.mpr ⟨⟨a,lim⟩,rfl⟩,hit,bad⟩

theorem invoice_law : InvoiceLaw := by
  intro t n k d w h m b
  have p := minimum_law t n k d w h
  exact width_law _ _ _ _ _ p p m b

theorem dedicated_law : DedicatedLaw := by
  intro k t lim
  apply (Shortest.positive_law _ _ _ _ _).mpr
  constructor
  · intro i hi
    change i<k+1 at hi
    refine ⟨i,hi,Nat.le_trans hi lim,?_⟩
    change decide (min i k=i)=true
    exact decide_eq_true (Nat.min_eq_left (Nat.le_of_lt_succ hi))
  · exact (Shortest.start_law _ _ _ _).mpr
      (LineItems.build_law t (k+1) k lim (Nat.lt_succ_self _)).1

theorem triangle_law : TriangleLaw := by
  apply (Shortest.positive_law 4 3 1 _ _).mpr
  constructor
  · intro i hi
    change i<3 at hi
    by_cases e : i=2
    · subst i; exact ⟨1,show 1<2 by decide,show 1<4 by decide,rfl⟩
    · exact ⟨0,Nat.zero_lt_succ _,Nat.zero_lt_succ _,
        show decide (0<3 ∧ 0+i≠2)=true from decide_eq_true (by omega)⟩
  · apply (Shortest.start_law 4 3 1 triangle).mpr
    intro w
    refine ⟨2-w 0,show 2-w 0<3 by omega,?_⟩
    intro i hi _
    have e : i=0 := by change i<1 at hi;omega
    subst i
    change decide (w 0<3 ∧ w 0+(2-w 0)≠2)=false
    exact decide_eq_false (by omega)

theorem workshop_law : WorkshopLaw := by
  exact ⟨minimum_law 4 3 2 _ _ (dedicated_law 2 4 (show 2<4 by decide)),
    minimum_law 4 3 1 _ _ triangle_law,minimum_law 3 2 0 _ _ Shortest.control_law.2.1⟩

theorem buyer_law : BuyerLaw :=
  fun m s => stamp_law _ _ _ _ _ workshop_law.1 workshop_law.2.1 m s

theorem mistake_law : MistakeLaw := by
  have p := workshop_law.2.2
  refine ⟨Shortest.control_law.1,(stamp_law _ _ _ _ _ p p 3 3).mpr (Nat.le_refl 3),?_⟩
  intro h
  exact Nat.not_succ_le_self 2 ((stamp_law _ _ _ _ _ p p 3 2).mp h)
end Parcel
