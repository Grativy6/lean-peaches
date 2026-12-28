import DuoDensity
open Stripes Stripes.Duo Stripes.Reentry Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
set_option Elab.async false

namespace LatePrice

def eqN (a b : Nat) := a = b
def ltN (a b : Nat) := a < b
def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
def timesN (a b : Nat) := a*b
def nextN (a : Nat) := a+1
def paid (n x : Nat) := ∃ c : Nat,
  2^83*c ≤ 1574122160956548404568*n+74*2^83 ∧
  x + n/2^74 ≤ c + (n+(2^77-1))/2^77
def improved (n : Nat) := 1624494070107157953509377≤n
def reported (a n c : Nat) := (startsIn a n).card=c
def earlier (n : Nat) := 1650509502228355999000049≤n
def previous : Nat := 1624494070107157953509376
def witness : Nat := 264403331723170239829

def Below : Nat → Nat → Prop :=
fun n x => ltN (timesN (timesN 6 1024) x) n

def Protects : Nat → Prop :=
fun t => allN (fun n => allN (fun x => implies (leN t n)
  (implies (paid n x) (Below n x))))

def HandoffLaw : Prop :=
allN (fun a => allN (fun n => allN (fun x => implies (reported a n x) (paid n x))))

def OriginalLaw : Prop :=
allN (fun a => allN (fun n => allN (fun x => implies (reported a n x)
  (implies (earlier n) (Below n x)))))

def ImprovedLaw : Prop :=
allN (fun a => allN (fun n => allN (fun x => implies (reported a n x)
  (implies (improved n) (Below n x)))))

def PriceLaw : Prop :=
allN (fun t => iffP (Protects t) (improved t))

def BoundaryLaw : Prop :=
both (paid previous witness) (both (eqN (timesN (timesN 6 1024) witness) previous)
  (both (negP (improved previous)) (improved (nextN previous))))

private def r : Nat := evenX-31
private theorem one_period {e : Nat} (a t : Nat) (low : r<2^e) :
    (seen {r} e a (2^e*t)).card=t := by
  obtain ⟨T,good,qty,eq⟩ := rotate (S:={r}) (e:=e) (by simpa) a (2^e*t)
  rw [eq,RunMass.period good,qty,card_singleton,mul_one]

private theorem longer {S : Finset Nat} {e a n m : Nat} (le : n≤m) :
    (seen S e a n).card ≤ (seen S e a m).card := by
  apply card_le_card
  intro j mem
  obtain ⟨x,y⟩ := mem_filter.mp mem
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp x).trans_le le),y⟩

private theorem entries (a n : Nat) :
    n/2^74 ≤ (seen {r} 74 a n).card := by
  calc
    _ = (seen {r} 74 a (2^74*(n/2^74))).card := (one_period a _ (by decide)).symm
    _ ≤ _ := longer (Nat.mul_div_le n _)

private theorem passes (a n : Nat) :
    (seen {r} 77 a n).card ≤ (n+(2^77-1))/2^77 := by
  have enough : n ≤ 2^77*((n+(2^77-1))/2^77) := by
    norm_num only [Nat.reducePow,Nat.reduceSub]
    omega
  exact (longer enough).trans_eq (one_period a _ (by decide))

private theorem keep (a n : Nat)
    (gate : ∀ {s : Nat}, Stripes.Slide.fullBlock s → s%2^83 ∈ retained) (known : lateWords ⊆ clear 38) :
    (startsIn a n).card + (seen {r} 74 a n).card ≤
      (seen (pool 38) 83 a n).card + (seen {r} 77 a n).card := by
  let S := startsIn a n
  let occupied := seen (pool 38) 83 a n
  let first := seen {r} 74 a n
  let omitOne := seen {r} 77 a n
  have sub : omitOne ⊆ first := by
    intro i h
    obtain ⟨lo,R⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨lo,?_⟩
    rw [← Nat.mod_mod_of_dvd (a+i) (pow_dvd_pow 2 (by decide : 74≤77)),
        mem_singleton.mp R, Nat.mod_eq_of_lt (by decide : r<2^74)]
    exact mem_singleton_self _
  have split (i : Nat) (a1 : i∈first \ omitOne) : (a+i)%2^83 ∈ lateWords := by
    obtain ⟨ok,out⟩ := mem_sdiff.mp a1
    obtain ⟨h,re⟩ := mem_filter.mp ok
    exact late_shape.mpr ⟨mem_singleton.mp re,fun eq => out (mem_filter.mpr ⟨h,mem_singleton.mpr eq⟩)⟩
  have dis : Disjoint S (first \ omitOne) := by
    refine disjoint_left.mpr fun i x y => ?_
    exact (mem_sdiff.mp (gate (mem_filter.mp x).2)).2 (split i y)
  have left : S ⊆ occupied := by
    intro i h
    obtain ⟨lo,F⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨lo,(mem_sdiff.mp (gate F)).1⟩
  have right : first \ omitOne ⊆ occupied := by
    intro i h
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp h).1).1,
      (known.trans (clear_subset _)) (split i h)⟩
  have together := card_le_card (union_subset left right)
  rw [card_union_of_disjoint dis,card_sdiff_of_subset sub] at together
  have bound := card_le_card sub
  change S.card + first.card ≤ occupied.card + omitOne.card
  omega

private theorem pool_bound (a n : Nat) (rate : drift (pool 38) 83 74) :
    2^83*(seen (pool 38) 83 a n).card ≤ 1574122160956548404568*n+74*2^83 := by
  have raw := (abs_sub_le_iff.mp (rate a n)).1
  rw [precise_counts.1] at raw
  change ((seen (pool 38) 83 a n).card:ℝ) - n * (1574122160956548404568/2^83) ≤ 74 at raw
  have H : (2:ℝ)^83 * (seen (pool 38) 83 a n).card ≤ 1574122160956548404568*n+74*2^83 := by
    linarith
  exact_mod_cast H

private theorem strict {n c : Nat} (enough : improved n) (ok : paid n c) :
    6144*c<n := by
  obtain ⟨q,X,Y⟩ := ok
  unfold improved at enough
  norm_num only [Nat.reducePow, Nat.reduceSub, Nat.reduceMul] at X Y
  by_cases far : 86*18889465931478580854784 ≤ n
  · by_cases large : 87*18889465931478580854784 ≤ n
    · have : 87 ≤ n/18889465931478580854784 := by omega
      omega
    · have : 86 ≤ n/18889465931478580854784 := by omega
      have : (n+151115727451828646838271)/151115727451828646838272 ≤ 11 := by omega
      omega
  · omega

private theorem boundary : paid 1624494070107157953509376 264403331723170239829 := by
  exact ⟨264403331723170239903, by decide +kernel⟩

theorem handoff_law : HandoffLaw := by
  intro a n x W
  refine ⟨_,pool_bound a n (Stripes.Duo.pool_drift (by decide : 3≤38) (by decide)),?_⟩
  change (startsIn a n).card=x at W
  rw [←W]
  exact (Nat.add_le_add_left (entries a n) _).trans
    ((keep a n Stripes.Duo.eligible Stripes.Duo.late_clear).trans (Nat.add_le_add_left (passes a n) _))

theorem original_law : OriginalLaw := by
  intro a n x W H
  change (startsIn a n).card=x at W
  rw [← W]
  exact Stripes.Duo.strict_interval a H

theorem improved_law : ImprovedLaw := by
  intro a n x W H
  exact strict H (handoff_law a n x W)

theorem price_law : PriceLaw := by
  intro t
  constructor
  · intro T
    by_contra h
    unfold improved at h
    have E : 6144*264403331723170239829<1624494070107157953509376 :=
      T _ _ (show t≤1624494070107157953509376 by omega) boundary
    exact (by decide +kernel : ¬(6144*264403331723170239829<1624494070107157953509376)) E
  · intro H n x C A
    change t≤n at C
    exact strict (Nat.le_trans H C) A

theorem boundary_law : BoundaryLaw := by
  refine ⟨boundary,?_,?_,?_⟩ <;>
    simp only [eqN,timesN,previous,witness,negP,improved,nextN] <;> decide +kernel

end LatePrice
