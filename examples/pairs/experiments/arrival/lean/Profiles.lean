import Damage

namespace Menu
open Damage SevenDesk SevenDesk.Site
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 6000

abbrev cheap (k : Nat) (a b c d : ℤ) :=
  a+b+c+d=0 ∧ a.natAbs+b.natAbs+c.natAbs+d.natAbs≤2*k
def allowed (k : Nat) (g : Row) :=
  ∃ a b c d : ℤ, cheap k a b c d ∧ g=mark a b c d
def fits (k : Nat) (gs : List Row) := ∀ g∈gs, allowed k g

def miss (g : Row) (i j : Site) : Nat := if g i=g j then 1 else 0
def lost (i j : Site) : List Row → Nat
  | [] => 0
  | g::gs => miss g i j+lost i j gs
def Safe (k n m : Nat) (gs : List Row) :=
  fits k gs ∧ gs.length=n ∧ ∀ i j : Site, i≠j → lost i j gs ≤ m
abbrev load (g : Row) :=
  change (g ab) (g p) + change (g ac) (g p) + change (g ad) (g p) +
  change (g bc) (g p) + change (g bd) (g p) + change (g cd) (g p)

def node (i : Fin 6) (j : Fin 6) : Site × Site :=
  let a := min i.val j.val
  let b := max i.val j.val
  match a,b with
  | 0,1 => (cd,p)  | 0,2 => (bc,p)  | 0,3 => (ac,cd)
  | 0,4 => (bc,cd) | 0,5 => (ac,p)  | 1,2 => (bd,p)
  | 1,3 => (bd,cd) | 1,4 => (ad,cd) | 1,5 => (ad,p)
  | 2,3 => (ab,bd) | 2,4 => (ab,bc) | 2,5 => (ab,p)
  | 3,4 => (ab,cd) | 3,5 => (ab,ac) | _,_ => (ab,ad)

abbrev edge (i j : Fin 6) (gs : List Row) :=
  lost (node i j).1 (node i j).2 gs
abbrev star (g : Row) :=
  ∃ i : Fin 6, ∀ j : Fin 6, i≠j → miss g (node i j).1 (node i j).2=1

abbrev first (g : Row) := miss g bc bd + miss g ab p + miss g ac ad
abbrev second (g : Row) := miss g ab cd + miss g ac bd + miss g ad bc
abbrev third (g : Row) := miss g cd p + miss g ac bc + miss g ad bd
abbrev triangle (g : Row) := 2 ≤ first g ∨ 2 ≤ second g ∨ 2 ≤ third g

def shift (k : Nat) (x : Fin (2*k+1)) : ℤ := x.val-(k:ℤ)
abbrev table (k : Nat) (property : Row → Prop) :=
  ∀ x y z : Fin (2*k+1),
    let a:=shift k x
    let b:=shift k y
    let c:=shift k z
    let d:= -(a+b+c)
    cheap k a b c d → property (mark a b c d)

theorem totalBox (k : Nat) (property : Row → Prop) (h : table k property)
    (g : Row) (q : allowed k g) : property g := by
  obtain ⟨a,b,c,d,⟨bal,cost⟩,rfl⟩ := q
  have encode (t : ℤ) (l : -(k:ℤ)≤t) (u : t≤k) :
      ∃ x : Fin (2*k+1),shift k x=t := by
    refine ⟨⟨(t+k).toNat,by omega⟩,?_⟩
    simp only [shift]
    omega
  obtain ⟨x,hx⟩ := encode a (by omega) (by omega)
  obtain ⟨y,hy⟩ := encode b (by omega) (by omega)
  obtain ⟨z,hz⟩ := encode c (by omega) (by omega)
  have r := h x y z
  dsimp only at r
  rw [hx,hy,hz,show -(a+b+c)=d by omega] at r
  exact r ⟨bal,cost⟩

theorem singleRow (g : Row) (q : allowed 1 g) : load g≤1 := by
  exact totalBox 1 (fun x => load x≤1) (by decide +kernel) _ q
theorem doubleRow (g : Row) (q : allowed 2 g) : star g := by
  exact totalBox 2 star (by decide +kernel) _ q
theorem tripleRow (g : Row) (q : allowed 3 g) : triangle g := by
  exact totalBox 3 triangle (by decide +kernel) _ q

theorem sym (i j : Fin 6) : node i j=node j i := by
  unfold node
  rw [Nat.min_comm i.val j.val,Nat.max_comm i.val j.val]
theorem different : ∀ i j : Fin 6,(node i j).1 ≠ (node i j).2 := by
  decide +kernel
end Menu
