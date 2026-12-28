import Sieve

namespace Race
open Dial Fence Shell Sector Direction Sieve
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {n m i j k a b c d p q u v x y r s h : Int}

abbrev Pool := Int → Int → Prop
def raw : Pool := fun _ _ => True
def active : Pool := fun x y => live x ∧ live y
def counted : Pool := fun x y => live x ∧ live y ∧ points x=points y
def Earliest (R : Pool) (a b : Int) :=
  0<a ∧ a<b ∧ Twins 1000 a b ∧ R a b ∧
  ∀ i j,0<i → i<j → Twins 1000 i j → R i j → b≤j

def duel (i : Int) := display 1000 i == display 1000 (i+4181)
def both (i : Int) := occupied i && occupied (i+4181)
def sameCount (i : Int) := both i && points i == points (i+4181)
theorem cut0 : (upto 2).all (fun i => !(duel i))=true := by decide +kernel
theorem cut1 : (upto 150).all (fun i => !(duel i && both i))=true := by decide +kernel
theorem cut2 : (upto 267).all (fun i => !(duel i && sameCount i))=true := by decide +kernel

theorem narrow_first (a : 0<i) (b : i<j) (v : j<4450) (g : Twins 1000 i j) :
    j=i+4181 ∧ duel i=true := by
  have s := gaps a b (by omega) g
  unfold six at s
  have t : j=i+4181 := by omega
  exact ⟨t,beq_iff_eq.mpr (t ▸ agree.mp g)⟩

theorem hit1 (a : 0<i) : both i=true ↔ active i (i+4181) := by
  rw [both,Bool.and_eq_true,live_test a,live_test (by omega)];rfl
theorem hit2 (a : 0<i) : sameCount i=true ↔ counted i (i+4181) := by
  rw [sameCount,Bool.and_eq_true,hit1 a,beq_iff_eq];unfold counted active;exact and_assoc
theorem plain : Earliest raw 3 4184 := by
  refine ⟨by decide,by decide,agree.mpr (by decide +kernel),trivial,?_⟩
  intro i j a b h _
  by_cases e : 4184≤j
  · exact e
  obtain ⟨m,f⟩ := narrow_first a b (by omega) h
  have k := List.all_eq_true.mp cut0 i (within.mpr (by omega))
  simp [f] at k
theorem living : Earliest active 151 4332 := by
  refine ⟨by decide,by decide,agree.mpr (by decide +kernel),
    (hit1 (by decide : (0:Int)<151)).mp (by decide +kernel),?_⟩
  intro i j a b h d
  by_cases e : 4332≤j
  · exact e
  obtain ⟨m,f⟩ := narrow_first a b (by omega) h
  have k := List.all_eq_true.mp cut1 i (within.mpr (by omega))
  subst j
  simp [f,(hit1 a).mpr d] at k
theorem census : Earliest counted 268 4449 := by
  refine ⟨by decide,by decide,agree.mpr (by decide +kernel),
    (hit2 (by decide : (0:Int)<268)).mp (by decide +kernel),?_⟩
  intro i j a b h d
  by_cases e : 4449≤j
  · exact e
  obtain ⟨m,f⟩ := narrow_first a b (by omega) h
  have k := List.all_eq_true.mp cut2 i (within.mpr (by omega))
  subst j
  simp [f,(hit2 a).mpr d] at k
theorem petals : Earliest profile 3025 20736 := by
  refine ⟨by decide,by decide,agree.mpr (by decide +kernel),
    (match_iff (by decide : (0:Int)<3025)).mp (by decide +kernel),?_⟩
  intro i j a b h d
  by_cases e : 20736≤j
  · exact e
  exact (safe a b (by omega) h d).elim
end Race
