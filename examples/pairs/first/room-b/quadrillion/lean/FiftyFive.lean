import AtK
open Window.Settling Window.Roots Polynomial
open Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 2400000
set_option Elab.async false

namespace FiftyFive

def eqN (a b : Nat) := a = b
def leN (a b : Nat) := a ≤ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def both (a b : Prop) := a ∧ b
def either (a b : Prop) := a ∨ b
def allN (f : Nat → Prop) := ∀ i, f i
def someN (f : Nat → Prop) := ∃ i, f i
def plusN (a b : Nat) := a+b
def asN (z : ℤ) := z.toNat
def powTwo (k : ℕ) := 2^k
def low (k e : ℕ) := k % 2^e
def someList (P : List Nat → Prop) := ∃ xs,P xs
def inList (n : ℕ) (xs : List Nat) := n∈xs
def uniqueRows (xs : List Nat) := xs.Nodup
def lengthN (xs : List Nat) := xs.length

def address (d : ℕ) (z : D) := (view d z).val

def reaches (k d r : ℕ) : Prop :=
  ∀ b : ℕ, ∃ n : ℕ, n%2^d = r ∧ (2:ℤ)^b ∣ (cleared k).eval (n:ℤ)

def Allowance : Nat :=
asN 1082027908414798

def Count : Nat :=
asN 1082027908414794

def Roster : Nat → Nat → Nat → Prop :=
fun k q n => someList (fun xs => both (uniqueRows xs) (both
  (allN (fun r => iffP (reaches k q r) (inList r xs))) (eqN (lengthN xs) n)))

def Reads : Nat → Nat → Prop :=
fun k q => allN (fun m => allN (fun x => allN (fun y =>
  implies (reaches k m x) (implies (reaches k m y)
    (implies (eqN (low x q) (low y q)) (eqN x y))))))

def Twins : Nat → Nat → Prop :=
fun k x => both (reaches k 55 x) (reaches k 55 (plusN x (powTwo 54)))

def Six : Nat → Prop :=
fun x => either (eqN x (asN 1038076369135624))
  (either (eqN x (asN 911008822460434))
  (either (eqN x (asN 1067625790570534))
  (either (eqN x (asN 103583370444822))
  (either (eqN x (asN 1002456669085707))
  (eqN x (asN 1043008923369487))))))

def ExactLaw : Prop :=
someN (fun b => allN (fun q => implies (leN b q) (Roster Allowance q Count)))

def DepthLaw : Prop :=
allN (fun q => implies (leN 55 q) (Roster Allowance q Count))

def PairLaw : Prop :=
allN (fun x => iffP (Twins Allowance x) (Six x))

def ThresholdLaw : Prop :=
allN (fun q => iffP (Reads Allowance q) (leN 55 q))

/- The finite ending formulation from #116, specialized to equality. -/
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

private theorem see (d : ℕ) (x : D) :
    view d (address d x:D) = view d x := by
  rw [address,map_natCast]
  exact ZMod.natCast_zmod_val _

private theorem drop_digits {d q : ℕ} (H : d≤q) (x : D) :
    address q x % 2^d=address d x := by
  rw [←slot,address,coarsen H (see q x)]
  rfl

private theorem roster_image (k q n : ℕ) :
    Roster k q n ↔ ((places k).image (address q)).card=n := by
  let W := (places k).image (address q)
  constructor
  · rintro ⟨xs,h,r,e⟩
    have eq : W = xs.toFinset := Finset.ext fun z => by
      rw [List.mem_toFinset]
      exact (lift_iff _ _ _).symm.trans (r z)
    change W.card=n
    rw [eq,List.toFinset_card_of_nodup h]
    exact e
  · intro e
    refine ⟨W.toList,W.nodup_toList,?_,?_⟩
    · intro z
      exact (lift_iff _ _ _).trans Finset.mem_toList.symm
    · change W.toList.length=n
      rwa [Finset.length_toList]

private theorem exact_iff (k n : ℕ) :
    (∃ b, ∀ q, b≤q → Roster k q n) ↔ (places k).card=n := by
  obtain ⟨d,h⟩ := separate (places k)
  have count (q : ℕ) (L : d≤q) :
       ((places k).image (address q)).card=(places k).card :=
    Finset.card_image_iff.mpr fun _ a _ b e => h a b (agree L e)
  constructor
  · rintro ⟨b,H⟩
    rw [← count (d+b) (by omega)]
    exact (roster_image _ _ _).mp (H (d+b) (by omega))
  · exact fun N => ⟨d, fun q L => (roster_image _ _ _).mpr ((count _ L).trans N)⟩

theorem exact_law : ExactLaw := by
  exact (exact_iff _ _).mpr Stripes.four_exact

/- Check the width cap and all possible old words on the final split. -/
private def highWords : List ℕ :=
  [19052474878617608, 18925407331942418, 19082024300052518, 18117981879926806, 19016855178567691, 19057407432851471]

private def inspected : Stripes.Tree.Cover → Bool
  | .fork l r => inspected l && inspected r
  | .leaf _ _ c H x =>
    decide (H≤55 ∧ (H=55 → c≠0 → x∈highWords))

private theorem look {s : Stripes.Tree.Cover} (h : inspected s=true) (n a d : ℕ) :
    let p := Stripes.Tree.query Stripes.K a d n s
    p.1≤55 ∧ (p.1=55 → p.2=true → Stripes.K<n%2^55 → n%2^55∈highWords) := by
  induction s generalizing a d with
  | fork l r L R =>
    rw [inspected,Bool.and_eq_true] at h
    rw [Stripes.Tree.query]
    split
    · exact L h.1 _ _
    · exact R h.2 _ _
  | leaf c v code H x =>
    simp only [inspected,decide_eq_true_eq] at h
    simp only [Stripes.Tree.query,decide_eq_true_eq]
    refine ⟨h.1,?_⟩
    rintro rfl (inl | ⟨active,eq⟩) large
    · omega
    · rw [eq]
      exact h.2 rfl active

private theorem top (n : ℕ) :
    let p := Stripes.Tree.address n
    p.1≤55 ∧ (p.1=55 → p.2=true → Stripes.K<n%2^55 → n%2^55∈highWords) :=
  look (s:=Stripes.Tree.Example.part0d0) (by decide +kernel) n 0 0

private theorem oneMatch (n : ℕ)
    (oracle : Stripes.Tree.Correct Stripes.K n (Stripes.Tree.address n))
    (z : D) (Z : z∈places Stripes.K)
    (F : view (Stripes.Tree.address n).1 z=view (Stripes.Tree.address n).1 (n:D)) :
    (Stripes.Tree.address n).2=true ∧
       ∀ w ∈ places Stripes.K, view (Stripes.Tree.address n).1 w=view (Stripes.Tree.address n).1 (n:D) → z=w := by
  unfold Stripes.Tree.Correct at oracle
  split at oracle
  · rename_i h
    exact ⟨h,fun w W G => oracle.unique ⟨Z,F⟩ ⟨W,G⟩⟩
  · exact (oracle ⟨z,Z,F⟩).elim

private theorem enough (oracle : ∀ n, Stripes.Tree.Correct Stripes.K n (Stripes.Tree.address n))
    {q : ℕ} (h : 55≤q) : Set.InjOn (address q) (places Stripes.K : Set D) := by
  intro z Z w W e
  let n := address q z
  have E : view q z = view q w := ZMod.val_injective _ e
  have M : view q z = view q (n:D) := (see q z).symm
  have L := (top n).1.trans h
  exact (oneMatch n (oracle n) z Z (coarsen L M)).2 w W (coarsen L (E.symm.trans M))

theorem depth_law : DepthLaw := by
  intro q h
  apply (roster_image _ _ _).mpr
  exact (Finset.card_image_iff.mpr (enough Stripes.Tree.address_iff h)).trans Stripes.four_exact

private theorem saw (y : ℕ) (h : Stripes.Tree.address y=(55,true)) (s : y<2^55) :
    reaches Stripes.K 55 y := by
  have c := Stripes.Tree.address_iff y
  rw [h] at c
  change ∃! z, Stripes.Tree.Matches Stripes.K y 55 z at c
  obtain ⟨z,⟨Z,E⟩,_⟩ := c
  apply (lift_iff _ _ _).mpr
  exact Finset.mem_image.mpr ⟨z,Z,by rw [address,E,map_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt s]⟩

private theorem above (x : ℕ) :
    x+2^54 ∈ highWords → Six x := by
  simp only [highWords,List.mem_cons,List.not_mem_nil,or_false,Six,eqN,asN,either]
  norm_num

theorem pair_law : PairLaw := by
  intro x
  constructor
  · rintro ⟨L,R⟩
    obtain ⟨z,Z,E⟩ := Finset.mem_image.mp ((lift_iff _ _ _).mp L)
    obtain ⟨w,W,F⟩ := Finset.mem_image.mp ((lift_iff _ _ _).mp R)
    let y := x+2^54
    change address 55 w=y at F
    have lim : y<2^55 := F ▸ ZMod.val_lt (view 55 w)
    have keep : view 55 w=view 55 (y:D) := by rw [←F];exact (see 55 w).symm
    have hit := oneMatch y (Stripes.Tree.address_iff y) w W (coarsen (top y).1 keep)
    have full : (Stripes.Tree.address y).1=55 := by
      by_contra short
      have lt : (Stripes.Tree.address y).1≤54 := by have := (top y).1;omega
      have same : view 54 z = view 54 w := by
        apply ZMod.val_injective
        change address 54 z=address 54 w
        rw [←drop_digits (q:=55) (by decide) z,←drop_digits (q:=55) (by decide) w,E,F]
        exact (Nat.add_mod_right x (2^54)).symm
      have ne := hit.2 z Z ((coarsen lt same).trans (coarsen (top y).1 keep))
      have u := (congrArg (address 55) ne).trans E
      rw [F] at u
      unfold y at u;omega
    apply above
    have lo : Stripes.K < y := by unfold Stripes.K y;omega
    have G := (top y).2 full hit.1 (by rwa [Nat.mod_eq_of_lt lim])
    rwa [Nat.mod_eq_of_lt lim] at G
  · intro S
    simp only [Six,either,eqN] at S
    rcases S with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals exact ⟨saw _ (by decide +kernel) (by decide),saw _ (by decide +kernel) (by decide)⟩

theorem threshold_law : ThresholdLaw := by
  intro q
  constructor
  · intro P
    let x := asN 1038076369135624
    have T := (pair_law x).mpr (Or.inl rfl)
    by_contra small
    have L : q ≤ 54 := by change ¬55≤q at small;omega
    have E : x%2^q=(x+2^54)%2^q := by
      have t := congrArg (fun r => r%2^q) (Nat.add_mod_right x (2^54))
      simpa only [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 L)] using t.symm
    have U : x=x+2^54 := P _ _ _ T.1 T.2 E
    omega
  · intro H m x y X Y E
    change x%2^q=y%2^q at E
    obtain ⟨z,Z,rfl⟩ := Finset.mem_image.mp ((lift_iff _ _ _).mp X)
    obtain ⟨w,W,rfl⟩ := Finset.mem_image.mp ((lift_iff _ _ _).mp Y)
    rcases le_total m q with L|L
    · have lt (u : D) : address m u<2^q :=
        (ZMod.val_lt _).trans_le (Nat.pow_le_pow_right (by decide) L)
      rwa [Nat.mod_eq_of_lt (lt z),Nat.mod_eq_of_lt (lt w)] at E
    · rw [drop_digits L,drop_digits L] at E
      exact congrArg (address m) (enough Stripes.Tree.address_iff H Z W E)

end FiftyFive
