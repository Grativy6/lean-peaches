import Arrival

/- Room A. Adapted from Room B's FiftyFive.lean in the #120 basket.
   Keep the general equivalence without the single large example. -/
open Window.Settling Window.Roots Polynomial Finset
open scoped Classical
noncomputable section
namespace WordCount
def address (d : ℕ) (z : D) := (view d z).val

def reaches (k d r : ℕ) : Prop :=
  ∀ b : ℕ, ∃ n : ℕ, n%2^d = r ∧ (2:ℤ)^b ∣ (cleared k).eval (n:ℤ)


def Roster (k q n : ℕ) : Prop :=
  ∃ xs : List ℕ, xs.Nodup ∧ (∀ r, reaches k q r ↔ r ∈ xs) ∧ xs.length=n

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
    · rwa [Finset.length_toList]

theorem exact_iff (k n : ℕ) :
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


def complete (k : ℕ) := ∃ d, ∀ q, d≤q → Roster k q k

theorem complete_iff (k : ℕ) : complete k ↔ (places k).card=k := exact_iff k k

end WordCount
