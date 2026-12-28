import RunCensus
open Window.Settling Window.Roots Stripes.Run Stripes.Density Stripes.Flow Polynomial
noncomputable section
set_option maxRecDepth 38000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 6000
set_option Elab.async false

namespace FourReadings

def eqN (a b : Nat) := a = b
def ltN (a b : Nat) := a < b
def leN (a b : Nat) := a ≤ b
def eqB (a b : Bool) := a = b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def negP (a : Prop) := ¬a
def allN (f : Nat → Prop) := ∀ i, f i
def someN (f : Nat → Prop) := ∃ i, f i
def plusN (a b : Nat) := a+b
def nextN (a : Nat) := a+1
abbrev Menu := List (Nat × Nat)
def put (r w : Nat) (l : Menu) := (r,w)::l
def nilBook : Menu := []
def bookSize (l : Menu) := l.length
def allLists (P : List Nat → Prop) := ∀ xs,P xs
def uniqueRows (xs : List Nat) := xs.Nodup
def inList (n : Nat) (xs : List Nat) := n∈xs
def lengthN (xs : List Nat) := xs.length
def pow2 (n : Nat) := 2^n
def low (k e : Nat) := k % 2^e
def badge (l : Menu) (k : Nat) := l.any fun p => k % 2^p.2 == p.1
def total (l : Menu) (e : Nat) := ((List.range (2^e)).filter (badge l)).length
def prediction := Stripes.Run.predicts
def small := (List.range 2049).filter prediction
def lit (b : Bool) := b = true

def address (d : ℕ) (z : D) := (view d z).val

def reaches (k d r : ℕ) : Prop :=
  ∀ b : ℕ, ∃ n : ℕ, n%2^d = r ∧ (2:ℤ)^b ∣ (cleared k).eval (n:ℤ)

def Keys : Menu :=
put 14 7 (
put 27 10 (
put 29 12 (
put 46 7 (
put 78 13 (
put 91 7 (
put 110 8 (
put 123 7 (
put 155 8 (
put 187 9 (
put 206 9 (
put 238 8 (
put 283 9 (
put 315 9 (
put 334 9 (
put 443 11 (
put 462 11 (
put 539 10 (
put 571 11 (
put 974 11 (
put 1012 12 (
put 1053 14 (
put 1102 11 (
put 1467 11 (
put 1486 14 (
put 1595 11 (
put 1614 11 (
put 1998 13 (
put 2036 14 nilBook))))))))))))))))))))))))))))

def Missing : Nat → Prop :=
fun k => allN (fun q => allLists (fun xs => implies (uniqueRows xs)
  (implies (allN (fun r => implies (inList r xs) (reaches k q r)))
    (leN (plusN (lengthN xs) 2) k))))

def CensusLaw : Prop :=
both (eqN (lengthN small) 127) (both (uniqueRows small)
  (allN (fun r => implies (inList r small)
    (allN (fun k => implies (eqN (low k 14) r) (Missing k))))))

def SpreadLaw : Prop :=
allN (fun k => implies (lit (badge Keys k)) (Missing k))

def EarlyLaw : Prop :=
allN (fun i => implies (leN i 2048) (eqB (badge Keys i) (prediction i)))

def CountLaw : Prop :=
both (eqN (bookSize Keys) 29) (eqN (total Keys 14) 975)

def PeriodLaw : Prop :=
allN (fun k => eqB (badge Keys k) (badge Keys (low k 14)))

def FlipLaw : Prop :=
allN (fun j => implies (ltN j 14)
  (someN (fun x => both (ltN (plusN x (pow2 j)) (pow2 14))
    (both (ltN (low x (nextN j)) (pow2 j))
       (negP (eqB (badge Keys x) (badge Keys (plusN x (pow2 j)))))))))

def shortage (k : ℕ) : Prop :=
  ∀ d : ℕ, ∀ xs : List ℕ, xs.Nodup → (∀ r∈xs, reaches k d r) → xs.length+2≤k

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

private theorem size_iff (k : ℕ) : shortage k ↔ (places k).card+2 ≤ k := by
  constructor
  · intro H
    obtain ⟨d,P⟩ := separate (places k)
    let xs := (places k).image (address d)
    have v := H d xs.toList xs.nodup_toList
      (fun r t => (lift_iff k d r).mpr (Finset.mem_toList.mp t))
    rwa [Finset.length_toList,show xs.card=(places k).card from Finset.card_image_iff.mpr P] at v
  · intro H d xs U V
    have S : xs.toFinset ⊆ (places k).image (address d) :=
      fun r t => (lift_iff k d r).mp (V r (List.mem_toFinset.mp t))
    have l := (Finset.card_le_card S).trans Finset.card_image_le
    rw [List.toFinset_card_of_nodup U] at l
    omega

theorem census_law : CensusLaw := by
  have old := Stripes.Run.census_classes
  refine ⟨old.1,old.2.1,fun x X k K => ?_⟩
  exact (size_iff k).mpr (old.2.2 x X k K)

private def certified (p : ℕ × ℕ) :=
  ∀ k : ℕ, k%2^p.2=p.1 → (places k).card+2 ≤ k

private theorem terminal {b e a d k : ℕ} (c h l p r q : ℕ)
    (rem : k%2^e=b) (lo : a<2^d)
    (a0 : c<a) (b0 : c≤b) (h0 : Stripes.observe b e a d c h 2)
    (a1 : l<a) (b1 : l≤b) (h1 : Stripes.observe b e a (d+1) l p 0)
    (a2 : r<a+2^d) (b2 : r≤b) (h2 : Stripes.observe b e (a+2^d) (d+1) r q 0) :
    (places k).card+2 ≤ k := by
  have L : a<2^(d+1) := by rw [pow_succ];omega
  have R : a+2^d<2^(d+1) := by rw [pow_succ];omega
  have now := observed_index lo a0 b0 h0 rem
  have left := observed_index L a1 b1 h1 rem
  have right := observed_index R a2 b2 h2 rem
  apply local_cost lo
  have t := Stripes.Flow.balance k lo
  omega

private theorem leaf14 : certified (14,7) := by
  intro k H
  change k%128=14 at H
  apply local_cost (by decide : 10<2^7)
  rw [Stripes.first_loss,ite_eq_left (by omega)]

private theorem leaf27 : certified (27,10) := by
  intro k H
  change k%1024=27 at H
  apply local_cost (by decide : 10<2^7)
  rw [Stripes.first_loss,ite_eq_left (by omega)]

private theorem leaf29 : certified (29,12) := by
  intro k H
  change k%4096=29 at H
  apply local_cost (by decide : 18<2^12)
  have fact := eighteen_odd (by omega : k%2=1)
  rw [fact.2.2 12 (by decide),ite_eq_left (by norm_num;omega)]

private theorem leaf46 : certified (46,7) := by
  intro k H
  change k%128=46 at H
  apply local_cost (by decide : 10<2^7)
  rw [Stripes.first_loss,ite_eq_left (by omega)]

private theorem leaf78 : certified (78,13) := by
  intro k H
  change k%8192=78 at H
  exact terminal (b:=78) (e:=13) (a:=138) (d:=10) 19 31 20 32 21 33 H (by decide)
    (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

private theorem leaf91 : certified (91,7) := by
  intro k H
  change k%128=91 at H
  apply local_cost (by decide : 10<2^7)
  rw [Stripes.first_loss,ite_eq_left (by omega)]

private theorem leaf110 : certified (110,8) := by
  intro k H
  change k%256=110 at H
  apply local_cost (by decide : 10<2^7)
  rw [Stripes.first_loss,ite_eq_left (by omega)]

private theorem leaf123 : certified (123,7) := by
  intro k H
  change k%128=123 at H
  apply local_cost (by decide : 10<2^7)
  rw [Stripes.first_loss,ite_eq_left (by omega)]

private theorem leaf155 : certified (155,8) := by
  intro k H
  change k%256=155 at H
  apply local_cost (by decide : 10<2^7)
  rw [Stripes.first_loss,ite_eq_left (by omega)]

private theorem leaf187 : certified (187,9) := by
  intro k H
  change k%512=187 at H
  exact terminal (b:=187) (e:=9) (a:=138) (d:=8) 13 21 14 23 15 24 H (by decide)
    (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

private theorem leaf206 : certified (206,9) := by
  intro k H
  change k%512=206 at H
  exact terminal (b:=206) (e:=9) (a:=138) (d:=8) 13 21 14 23 15 24 H (by decide)
    (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

private theorem leaf238 : certified (238,8) := by
  intro k H
  change k%256=238 at H
  apply local_cost (by decide : 10<2^7)
  rw [Stripes.first_loss,ite_eq_left (by omega)]

private theorem leaf283 : certified (283,9) := by
  intro k H
  change k%512=283 at H
  apply local_cost (by decide : 10<2^7)
  rw [Stripes.first_loss,ite_eq_left (by omega)]

private theorem leaf315 : certified (315,9) := by
  intro k H
  change k%512=315 at H
  exact terminal (b:=315) (e:=9) (a:=138) (d:=8) 13 21 15 24 14 23 H (by decide)
    (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

private theorem leaf334 : certified (334,9) := by
  intro k H
  change k%512=334 at H
  exact terminal (b:=334) (e:=9) (a:=138) (d:=8) 13 21 15 24 14 23 H (by decide)
    (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

private theorem leaf443 : certified (443,11) := by
  intro k H
  change k%2048=443 at H
  exact terminal (b:=443) (e:=11) (a:=394) (d:=9) 16 26 17 26 17 26 H (by decide)
    (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

private theorem leaf462 : certified (462,11) := by
  intro k H
  change k%2048=462 at H
  exact terminal (b:=462) (e:=11) (a:=394) (d:=9) 16 26 18 30 17 26 H (by decide)
    (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

private theorem leaf539 : certified (539,10) := by
  intro k H
  change k%1024=539 at H
  apply local_cost (by decide : 10<2^7)
  rw [Stripes.first_loss,ite_eq_left (by omega)]

private theorem leaf571 : certified (571,11) := by
  intro k H
  change k%2048=571 at H
  exact terminal (b:=571) (e:=11) (a:=138) (d:=9) 16 26 17 26 17 26 H (by decide)
    (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

private theorem leaf974 : certified (974,11) := by
  intro k H
  change k%2048=974 at H
  exact terminal (b:=974) (e:=11) (a:=394) (d:=9) 16 26 17 26 18 30 H (by decide)
    (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

private theorem leaf1012 : certified (1012,12) := by
  intro k H
  change k%4096=1012 at H
  apply local_cost (by decide : 18<2^12)
  have fact := eighteen_even (by omega : k%2=0)
  rw [fact.2.2 12 (by decide),ite_eq_left (by norm_num;omega)]

private theorem leaf1053 : certified (1053,14) := by
  intro k H
  change k%16384=1053 at H
  apply local_cost (by decide : 18<2^12)
  have fact := eighteen_odd (by omega : k%2=1)
  rw [fact.2.2 12 (by decide),ite_eq_left (by norm_num;omega)]

private theorem leaf1102 : certified (1102,11) := by
  intro k H
  change k%2048=1102 at H
  exact terminal (b:=1102) (e:=11) (a:=138) (d:=9) 16 26 18 30 17 26 H (by decide)
    (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

private theorem leaf1467 : certified (1467,11) := by
  intro k H
  change k%2048=1467 at H
  exact terminal (b:=1467) (e:=11) (a:=394) (d:=9) 16 26 17 26 17 26 H (by decide)
    (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

private theorem leaf1486 : certified (1486,14) := by
  intro k H
  change k%16384=1486 at H
  exact terminal (b:=1486) (e:=14) (a:=394) (d:=10) 19 31 20 32 20 32 H (by decide)
    (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

private theorem leaf1595 : certified (1595,11) := by
  intro k H
  change k%2048=1595 at H
  exact terminal (b:=1595) (e:=11) (a:=138) (d:=9) 16 26 17 26 17 26 H (by decide)
    (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

private theorem leaf1614 : certified (1614,11) := by
  intro k H
  change k%2048=1614 at H
  exact terminal (b:=1614) (e:=11) (a:=138) (d:=9) 16 26 17 26 18 30 H (by decide)
    (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

private theorem leaf1998 : certified (1998,13) := by
  intro k H
  change k%8192=1998 at H
  exact terminal (b:=1998) (e:=13) (a:=906) (d:=10) 19 31 21 33 20 32 H (by decide)
    (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

private theorem leaf2036 : certified (2036,14) := by
  intro k H
  change k%16384=2036 at H
  exact terminal (b:=2036) (e:=14) (a:=4114) (d:=13) 22 40 24 42 23 40 H (by decide)
    (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide +kernel)

private def every : Menu → Prop
 | [] => True
 | p::ps => certified p ∧ every ps

private theorem all_cases : every Keys := by
  exact ⟨leaf14,
 ⟨leaf27,
 ⟨leaf29,
 ⟨leaf46,
 ⟨leaf78,
 ⟨leaf91,
 ⟨leaf110,
 ⟨leaf123,
 ⟨leaf155,
 ⟨leaf187,
 ⟨leaf206,
 ⟨leaf238,
 ⟨leaf283,
 ⟨leaf315,
 ⟨leaf334,
 ⟨leaf443,
 ⟨leaf462,
 ⟨leaf539,
 ⟨leaf571,
 ⟨leaf974,
 ⟨leaf1012,
 ⟨leaf1053,
 ⟨leaf1102,
 ⟨leaf1467,
 ⟨leaf1486,
 ⟨leaf1595,
 ⟨leaf1614,
 ⟨leaf1998,
 ⟨leaf2036, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem member {m : Menu} (H : every m) {p} (T : p∈m) : certified p := by
  induction m with
  | nil => simp at T
  | cons a l ih =>
    rw [every] at H
    rcases List.mem_cons.mp T with rfl|t
    · exact H.1
    · exact ih H.2 t

theorem spread_law : SpreadLaw := by
  intro k H
  obtain ⟨p,T,W⟩ := List.any_eq_true.mp (show badge Keys k=true from H)
  exact (size_iff k).mpr ((member all_cases T) k (of_decide_eq_true (by simpa using W)))

theorem early_law : EarlyLaw := by
  have t : ∀ i : Fin 2049, badge Keys i.val = prediction i.val := by decide +kernel
  intro i I
  exact t ⟨i,Nat.lt_succ_of_le I⟩

theorem count_law : CountLaw := by
  exact ⟨rfl,by unfold eqN;decide +kernel⟩

theorem period_law : PeriodLaw := by
  have short : ∀ p∈Keys, p.2 ≤ 14 := by decide +kernel
  intro k
  unfold eqB badge low
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true,List.any_eq_true]
  apply exists_congr
  intro p
  apply and_congr_right
  intro T
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (short _ T))]

theorem flip_law : FlipLaw := by
  intro j h
  change j < 14 at h
  interval_cases j
  · exact ⟨14, by unfold ltN plusN pow2; decide, by unfold ltN low nextN pow2; decide,
    by unfold negP eqB; decide +kernel⟩
  · exact ⟨12, by unfold ltN plusN pow2; decide, by unfold ltN low nextN pow2; decide,
    by unfold negP eqB; decide +kernel⟩
  · exact ⟨10, by unfold ltN plusN pow2; decide, by unfold ltN low nextN pow2; decide,
    by unfold negP eqB; decide +kernel⟩
  · exact ⟨6, by unfold ltN plusN pow2; decide, by unfold ltN low nextN pow2; decide,
    by unfold negP eqB; decide +kernel⟩
  · exact ⟨11, by unfold ltN plusN pow2; decide, by unfold ltN low nextN pow2; decide,
    by unfold negP eqB; decide +kernel⟩
  · exact ⟨27, by unfold ltN plusN pow2; decide, by unfold ltN low nextN pow2; decide,
    by unfold negP eqB; decide +kernel⟩
  · exact ⟨29, by unfold ltN plusN pow2; decide, by unfold ltN low nextN pow2; decide,
    by unfold negP eqB; decide +kernel⟩
  · exact ⟨29, by unfold ltN plusN pow2; decide, by unfold ltN low nextN pow2; decide,
    by unfold negP eqB; decide +kernel⟩
  · exact ⟨29, by unfold ltN plusN pow2; decide, by unfold ltN low nextN pow2; decide,
    by unfold negP eqB; decide +kernel⟩
  · exact ⟨29, by unfold ltN plusN pow2; decide, by unfold ltN low nextN pow2; decide,
    by unfold negP eqB; decide +kernel⟩
  · exact ⟨590, by unfold ltN plusN pow2; decide, by unfold ltN low nextN pow2; decide,
    by unfold negP eqB; decide +kernel⟩
  · exact ⟨29, by unfold ltN plusN pow2; decide, by unfold ltN low nextN pow2; decide,
    by unfold negP eqB; decide +kernel⟩
  · exact ⟨78, by unfold ltN plusN pow2; decide, by unfold ltN low nextN pow2; decide,
    by unfold negP eqB; decide +kernel⟩
  · exact ⟨1053, by unfold ltN plusN pow2; decide, by unfold ltN low nextN pow2; decide,
    by unfold negP eqB; decide +kernel⟩

end FourReadings
