import Panel

namespace Barriers
open Candidates Inspect SmallMessages LocalTalk ColorCover Panel
set_option maxHeartbeats 40000000
set_option maxRecDepth 12288


-- Each entry contains a mask and evidence for why that entire set of
-- possible answers cannot be routed through the remaining questions.
abbrev Tip := Nat × Nat × Nat × Nat
abbrev Fork := Nat × List Tip
abbrev Wall := Nat × List Fork
abbrev Route := Nat × Nat × Nat × List Wall
def paints (ms : List Nat) := cover ms (ten.filter fun i => ms.any (fun m=>m.testBit i)) 0 0
theorem paints_law (ms : List Nat) (f : Nat → Bool) (p : paints ms=true) :
    ∃ m, m∈ms ∧ ∃ b, Mono f m b :=
  cover_law _ _ _ p

def fits (j k a b c i : Nat) :=
  (decide (i<120) && a.testBit (see i 0)) &&
     (b.testBit (see i j) && c.testBit (see i k))
def stuck (l x y z : Nat) :=
  (head x != head y) &&
    ((see x l == see y l) || ((head x != head z) && (head y != head z)))
def checkTip (j k l a b : Nat) (m : Tip) :=
  let (c,x,y,z) := m
  (fits j k a b c x && fits j k a b c y) &&
    (fits j k a b c z && stuck l x y z)
def checkFork (j k l a : Nat) (f : Fork) :=
  paints (f.2.map Prod.fst) && f.2.all (checkTip j k l a f.1)
def checkWall (j k l : Nat) (w : Wall) :=
  paints (w.2.map Prod.fst) && w.2.all (checkFork j k l w.1)
def checkRoute (v : Route) := v.2.2.2.all (checkWall v.1 v.2.1 v.2.2.1)

-- A single bit has only two leaves. Equal last inputs also force equal output.
theorem final_law (p : Plan) (r : Nat → Nat) (l x y z : Nat)
    (s : stuck l x y z=true)
    (diff : ∀ i j, i<120 → j<120 →
      (i=x ∨ i=y ∨ i=z) → (j=x ∨ j=y ∨ j=z) →
      output (step p (r (see i l))) = output (step p (r (see j l))) → head i=head j)
    (hx : x<120) (hy : y<120) (hz : z<120) : False := by
  simp only [stuck,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at s
  have eq (i j : Nat) (hi : i<120) (hj : j<120)
      (ai : i=x ∨ i=y ∨ i=z) (aj : j=x ∨ j=y ∨ j=z)
      (e : probe p (r (see i l))=probe p (r (see j l))) : head i=head j := by
    exact diff i j hi hj ai aj (by unfold step; rw [e])
  have ab := fun e => s.1 (eq x y hx hy (by simp) (by simp) e)
  rcases s.2 with a|⟨b,c⟩
  · exact ab (by rw [a])
  have ac := fun e => b (eq x z hx hz (by simp) (by simp) e)
  have bc := fun e => c (eq y z hy hz (by simp) (by simp) e)
  cases e : probe p (r (see x l)) <;> cases f : probe p (r (see y l)) <;>
    cases g : probe p (r (see z l)) <;> simp [e,f,g] at ab ac bc

theorem obstruction_law {u : Nat} {g : Nat → Code} {r : Nat → Nat} (G : Fan u g r)
    (p : Plan) (j k l : Nat) (win : ∀ i, i<120 →
     play p (r (see i 0)) (r (see i j)) (r (see i k)) (r (see i l)) = g (head i))
    (a : Nat) (fs : List Fork) (cert : checkWall j k l (a,fs)=true)
    (m : Bool) (A : Mono (fun i => probe p (r i)) a m) : False := by
  let q := branch p m
  have cf := Bool.and_eq_true_iff.mp cert
  obtain ⟨b,ib,n,B⟩ := paints_law (fs.map Prod.fst) (fun i => probe q (r i)) cf.1
  obtain ⟨⟨b',ts⟩,it,e⟩ := List.mem_map.mp ib
  change b'=b at e
  subst b'
  have ct := Bool.and_eq_true_iff.mp (List.all_eq_true.mp cf.2 _ it)
  let v := branch q n
  obtain ⟨c,ic,o,C⟩ := paints_law (ts.map Prod.fst) (fun i => probe v (r i)) ct.1
  obtain ⟨⟨c',x,y,z⟩,iw,e⟩ := List.mem_map.mp ic
  change c'=c at e
  subst c'
  have h := List.all_eq_true.mp ct.2 _ iw
  simp only [checkTip,Bool.and_eq_true] at h
  let w := branch v o
  have localStep (i : Nat) (t : fits j k a b c i=true) :
      i<120 ∧ output (step w (r (see i l))) = g (head i) := by
    simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at t
    refine ⟨t.1.1,?_⟩
    have d := win i t.1.1
    unfold play at d
    have t1 : step p (r (see i 0))=q := congrArg (branch p) (A _ t.1.2)
    have t2 : step q (r (see i j))=v := congrArg (branch q) (B _ t.2.1)
    have t3 : step v (r (see i k))=w := congrArg (branch v) (C _ t.2.2)
    rwa [t1,t2,t3] at d
  have each (i : Nat) (d : i=x ∨ i=y ∨ i=z) : fits j k a b c i=true := by
    rcases d with rfl|rfl|rfl
    · exact h.1.1
    · exact h.1.2
    · exact h.2.1
  refine final_law w r l x y z h.2.2 ?_ (localStep _ h.1.1).1
      (localStep _ h.1.2).1 (localStep _ h.2.1).1
  intro i t hi ht pi pt eq
  apply (G _ (world_law _ hi).1).2.2 _ (world_law _ ht).1
  exact (localStep _ (each _ pi)).2.symm.trans (eq.trans (localStep _ (each _ pt)).2)
end Barriers
