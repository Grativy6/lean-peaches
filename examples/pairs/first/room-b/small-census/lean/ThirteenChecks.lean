import BundleExact
import BlockGate
open Window.Settling Window.Roots Polynomial
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 8500000
set_option Elab.async false

namespace ThirteenChecks

def eqN (a b : Nat) := a = b
def ltN (a b : Nat) := a < b
def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def either (a b : Prop) := a ∨ b
def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
def someN (f : Nat → Prop) := ∃ i, f i
def plusN (a b : Nat) := a+b
def asN (z : ℤ) := z.toNat
def allLists (P : List Nat → Prop) := ∀ xs,P xs
def someList (P : List Nat → Prop) := ∃ xs,P xs
def inList (n : ℕ) (xs : List Nat) := n∈xs
def uniqueRows (xs : List Nat) := xs.Nodup
def lengthN (xs : List Nat) := xs.length

def address (d : ℕ) (z : D) := (view d z).val

def reaches (k d r : ℕ) : Prop :=
  ∀ b : ℕ, ∃ n : ℕ, n%2^d = r ∧ (2:ℤ)^b ∣ (cleared k).eval (n:ℤ)
def losses := (List.range 2049).filter Stripes.Run.predicts
def charge (k : ℕ) := if k ∈ losses then 2 else 0
def emptyG : List (List ℕ) := []
def putGroup (r : List ℕ) (rs : List (List ℕ)) := r::rs
def oneN (n : ℕ) := [n]
def pairN (n m : ℕ) := [n,m]
def memberG (r : List ℕ) (rs : List (List ℕ)) := r ∈ rs
def choices : List (ℕ × ℕ) := [
  (78,13), (187,9), (206,9), (315,9), (334,9), (443,11), (462,11), (571,11), (974,11), (1102,11), (1467,11), (1486,13), (1595,11), (1614,11), (1998,13), (2126,17), (2638,13), (4046,15), (4174,15), (5582,13)]
def offer (i : ℕ) :=
  let start := 47+128*i
  (choices.filter fun p =>
    (start+12)%2^p.2 == p.1 || (start+31)%2^p.2 == p.1).map Prod.fst
def modN (n m : ℕ) := n%m

def Missing : Nat → Prop :=
fun k => allN (fun q => allLists (fun xs => implies (uniqueRows xs)
  (implies (allN (fun r => implies (inList r xs) (reaches k q r)))
    (leN (plusN (lengthN xs) 2) k))))

def Flag : Nat → Prop :=
fun k => either (both (either (eqN (modN k 32) 14) (eqN (modN k 32) 27))
  (negP (either (eqN k 59) (either (eqN k 590) (either (eqN k 955)
    (either (eqN k 1083) (eqN k 1979)))))))
  (either (eqN k 29) (either (eqN k 1012) (either (eqN k 1053) (eqN k 2036))))

def Accurate : Nat → Nat → Prop :=
fun k d => someN (fun b => allN (fun q => implies (leN b q)
  (someList (fun xs => both (uniqueRows xs) (both
    (allN (fun r => iffP (reaches k q r) (inList r xs)))
    (eqN (plusN (lengthN xs) d) k))))))

def AllFull : Nat → Prop :=
fun s => allN (fun i => implies (ltN i 44) (Accurate (plusN s i) 0))

def Groups : List (List Nat) :=
putGroup (oneN 78) (
putGroup (oneN 571) (
putGroup (oneN 974) (
putGroup (oneN 1102) (
putGroup (oneN 1467) (
putGroup (oneN 1998) (
putGroup (oneN 2126) (
putGroup (oneN 4046) (
putGroup (oneN 4174) (
putGroup (pairN 187 206) (
putGroup (pairN 315 334) (
putGroup (pairN 443 462) (
putGroup (pairN 1595 1614) emptyG))))))))))))

def Share : List Nat → List Nat → Prop :=
fun a b => someN (fun x => both (inList x a) (inList x b))

def Covers : List Nat → Prop :=
fun xs => allN (fun j => implies (ltN j 47) (Share (offer j) xs))

def Grouped : List Nat → Prop :=
fun xs => allLists (fun r => implies (memberG r Groups) (Share r xs))

def CountLaw : Prop :=
both (eqN (lengthN losses) 127) (both (uniqueRows losses)
  (allN (fun k => implies (leN k 2048) (both (either (eqN (charge k) 0) (eqN (charge k) 2))
     (both (iffP (inList k losses) (eqN (charge k) 2)) (Accurate k (charge k)))))))

def PatternLaw : Prop :=
allN (fun k => implies (leN k 2048) (iffP (inList k losses) (Flag k)))

def FirstLaw : Prop :=
both (AllFull (asN 6063)) (allN (fun s => implies (AllFull s) (leN (asN 6063) s)))

def MaximumLaw : Prop :=
allN (fun s => someN (fun i => both (ltN i 45) (Missing (plusN s i))))

def OptionsLaw : Prop :=
allLists (fun xs => iffP (Covers xs) (Grouped xs))

def PriceLaw : Prop :=
both (allLists (fun xs => implies (Covers xs) (leN 13 (lengthN xs))))
  (someList (fun xs => both (Covers xs) (eqN (lengthN xs) 13)))

/- The finite ending formulation from #116, with the deficit in the equality. -/
private theorem field (k b n : ℕ) :
    view b (aeval (n:D) (cleared k)) = view b 0 ↔
      (2:ℤ)^b ∣ (cleared k).eval (n:ℤ) := by
  rw [aeval_def,←eval_map]
  change view b ((binaryPolynomial k).eval (n:D)) = view b 0 ↔ _
  rw [eval_nat,map_zero,view_dvd]

private theorem slot (d n : ℕ) : address d (n:D) = n%2^d := by
  rw [address,map_natCast,ZMod.val_natCast]

private theorem lift_iff (k d r : ℕ) :
    reaches k d r ↔ r∈(places k).image (address d) := by
  constructor
  · intro H
    let T := fun b : ℕ => {z : D | view b (aeval z (cleared k))=view b 0 ∧ view d z=view d r}
    have closed (b : ℕ) : IsClosed (T b) :=
      (visible (f:=fun z : D => aeval z (cleared k)) (cleared k).continuous_aeval 0 b).inter
        (visible (f:=id) continuous_id r d)
    have step (b : ℕ) : T (b+1) ⊆ T b := fun _ g => ⟨coarsen (Nat.le_succ b) g.1,g.2⟩
    have occupied (b : ℕ) : (T b).Nonempty := by
      obtain ⟨n,e,p⟩ := H b
      refine ⟨n,(field k b n).mpr p,?_⟩
      rw [map_natCast,map_natCast,←e, ZMod.natCast_mod]
    obtain ⟨z,Z⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      T step occupied (closed 0).isCompact closed
    refine Finset.mem_image.mpr ⟨z,(places_iff k z).mpr
       (PadicInt.ext_of_toZModPow.mp fun i => (Set.mem_iInter.mp Z i).1),?_⟩
    obtain ⟨n,e,_⟩ := H 0
    rw [address,(Set.mem_iInter.mp Z 0).2,map_natCast,ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (e ▸ Nat.mod_lt n (Nat.two_pow_pos d))
  · intro H
    obtain ⟨z,h,rfl⟩ := Finset.mem_image.mp H
    intro b
    let n := address (d+b) z
    have same : view (d+b) (n:D) = view (d+b) z := by
      rw [map_natCast]
      exact ZMod.natCast_zmod_val _
    refine ⟨n,?_,(field k b n).mp ?_⟩
    · rw [← slot,address,address,coarsen (Nat.le_add_right _ _) same]
    · have reb := coarsen (Nat.le_add_left _ _) same
      have test : view b (aeval (n:D) (cleared k))=view b (aeval z (cleared k)) := by
        rw [aeval_def,aeval_def,Polynomial.hom_eval₂,Polynomial.hom_eval₂,reb]
      rw [test,(places_iff k z).mp h]

private theorem separate (z : Finset D) :
    ∃ d, Set.InjOn (address d) (z : Set D) := by
  classical
  have pick (x y : D) : ∃ d, view d x=view d y → x=y := by
    by_cases h : x=y
    · exact ⟨0,fun _ => h⟩
    · have t : ¬∀ d, view d x=view d y := fun e => h (PadicInt.ext_of_toZModPow.mp e)
      obtain ⟨d,D0⟩ := not_forall.mp t
      exact ⟨d,fun u => (D0 u).elim⟩
  choose depth agree using pick
  let d := (z ×ˢ z).sup (fun p => depth p.1 p.2)
  refine ⟨d,?_⟩
  intro x X y Y E
  have U : view d x=view d y := by
    have V := congrArg (fun n : ℕ => (n : ZMod (2^d))) E
    simpa only [address,ZMod.natCast_zmod_val] using V
  exact agree x y (coarsen (Finset.le_sup (f:=fun p => depth p.1 p.2)
    (show (x,y) ∈ z ×ˢ z from Finset.mem_product.mpr ⟨X,Y⟩)) U)


private theorem agree {d q : ℕ} {x y : D} (H : d≤q)
    (e : address q x = address q y) : address d x=address d y :=
  congrArg ZMod.val (coarsen H (ZMod.val_injective _ e))

private theorem roster_image (k q n : ℕ) :
    (∃ xs : List ℕ, xs.Nodup ∧ (∀ r,reaches k q r ↔ r∈xs) ∧ xs.length+n=k) ↔ ((places k).image (address q)).card+n=k := by
  let W := (places k).image (address q)
  constructor
  · rintro ⟨xs,h,r,e⟩
    have eq : W = xs.toFinset := Finset.ext fun z => by
      rw [List.mem_toFinset]
      exact (lift_iff _ _ _).symm.trans (r z)
    change W.card+n=k
    rw [eq,List.toFinset_card_of_nodup h]
    exact e
  · intro e
    refine ⟨W.toList,W.nodup_toList,?_,?_⟩
    · intro z
      exact (lift_iff _ _ _).trans Finset.mem_toList.symm
    · rwa [Finset.length_toList]

private theorem exact_iff (k n : ℕ) :
    (Accurate k n) ↔ (places k).card+n=k := by
  obtain ⟨d,h⟩ := separate (places k)
  have count (q : ℕ) (L : d≤q) :
       ((places k).image (address q)).card=(places k).card :=
    Finset.card_image_iff.mpr fun _ a _ b e => h a b (agree L e)
  constructor
  · rintro ⟨b,H⟩
    rw [← count (d+b) (by omega)]
    exact (roster_image _ _ _).mp (H (d+b) (Nat.le_add_left _ _))
  · exact fun N => ⟨d, fun q L => (roster_image _ _ _).mpr (by rw [count _ L,N])⟩


private theorem size_iff (k : ℕ) : Missing k ↔ (places k).card+2 ≤ k := by
  constructor
  · intro H
    obtain ⟨d,P⟩ := separate (places k)
    let xs := (places k).image (address d)
    have v := H d xs.toList xs.nodup_toList
      (fun r t => (lift_iff k d r).mpr (Finset.mem_toList.mp t))
    change xs.toList.length + 2 ≤ k at v
    rwa [Finset.length_toList,show xs.card=(places k).card from Finset.card_image_iff.mpr P] at v
  · intro H d xs U V
    have S : xs.toFinset ⊆ (places k).image (address d) :=
      fun r t => (lift_iff k d r).mp (V r (List.mem_toFinset.mp t))
    have l := (Finset.card_le_card S).trans Finset.card_image_le
    rw [List.toFinset_card_of_nodup U] at l
    change xs.length+2≤k
    omega

theorem count_law : CountLaw := by
  obtain ⟨M,N,T⟩ := Stripes.Bundle.exact_count
  refine ⟨M,N,?_⟩
  intro k H
  have endpt : Accurate k (charge k) := (exact_iff _ _).mpr (T _ H)
  refine ⟨?_,?_,endpt⟩
  · unfold either eqN charge
    split <;> simp
  · unfold iffP eqN inList charge
    split <;> simp_all

theorem pattern_law : PatternLaw := by
  intro k low
  have L : k<2049 := Nat.lt_succ_of_le low
  simp only [iffP,inList,losses,List.mem_filter,List.mem_range,L,true_and,
    Stripes.Run.predicts,Flag,either,both,negP,eqN,modN,Stripes.Run.endCost]
  split <;> simp_all

private theorem forty_four (s : ℕ) : AllFull s ↔ Stripes.Slide.fullBlock s := by
  unfold AllFull allN implies ltN plusN Stripes.Slide.fullBlock
  simp only [exact_iff,Nat.add_zero]

theorem first_law : FirstLaw := by
  obtain ⟨B,T,_⟩ := Stripes.Longest.earliest
  exact ⟨(forty_four _).mpr B, fun s S => T s ((forty_four s).mp S)⟩

theorem maximum_law : MaximumLaw := by
  intro s
  obtain ⟨k,L,H,X⟩ := Stripes.Longest.earliest.2.2 s
  refine ⟨k-s,show k-s<45 by omega,(size_iff _).mpr ?_⟩
  rwa [plusN,Nat.add_sub_of_le L]

private theorem offers_small : ∀ i : Fin 47,
    ∃ r ∈ Groups, ∀ x∈r, x∈offer i.val := by decide +kernel

private theorem essential : ∀ r ∈ Groups, ∃ i : Fin 47, offer i.val=r := by decide +kernel

theorem options_law : OptionsLaw := by
  intro xs
  constructor
  · intro h r R
    obtain ⟨i,E⟩ := essential _ R
    rw [← E]
    exact h i.val i.isLt
  · intro h j J
    obtain ⟨r,R,S⟩ := offers_small ⟨j,J⟩
    obtain ⟨x,X,Y⟩ := h r R
    exact ⟨x,S x X,Y⟩

private def row (i : Fin 13) : List ℕ := Groups[i.val]'(show i.val < 13 from i.isLt)
private theorem disjoint : ∀ i j : Fin 13, ∀ z ∈ row i, z ∈ row j → i=j :=
  by decide +kernel

private theorem price (xs : List ℕ) (H : Grouped xs) : 13≤xs.length := by
  have hit (i : Fin 13) : ∃ z∈row i,z∈xs :=
    H (row i) (List.getElem_mem (l:=Groups) (n:=i.val) (by exact i.isLt))
  choose f S M using hit
  have inj : Function.Injective f := by
    intro i j e
    exact disjoint i j _ (S i) (e.symm ▸ S j)
  have sub : Finset.univ.image f ⊆ xs.toFinset := by
    intro z Z
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp Z
    exact List.mem_toFinset.mpr (M i)
  have bound := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at bound
  exact bound.trans (List.toFinset_card_le _)

theorem price_law : PriceLaw := by
  constructor
  · intro xs H
    exact price xs ((options_law xs).mp H)
  · let paper : List ℕ := [78,571,974,1102,1467,1998,2126,4046,4174,187,315,443,1595]
    refine ⟨paper,(options_law _).mpr ?_,rfl⟩
    have C : ∀ r∈Groups, ∃ z∈r,z∈paper := by unfold paper;decide +kernel
    exact C

end ThirteenChecks
