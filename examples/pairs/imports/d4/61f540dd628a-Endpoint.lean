import PricesAtTen
open Window.Settling Window.Roots Polynomial
open Stripes.Share Finset
open scoped Classical
noncomputable section
namespace Fragments

/- Room B's AllWindows.lean (#118) supplies the following bridge.
   Use the same finite meaning for both languages. -/
def address (d : ℕ) (z : D) := (view d z).val

def reaches (k d r : ℕ) : Prop :=
  ∀ b : ℕ, ∃ n : ℕ, n%2^d = r ∧ (2:ℤ)^b ∣ (cleared k).eval (n:ℤ)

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

theorem size_iff (k : ℕ) : shortage k ↔ (places k).card+2 ≤ k := by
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

def support (a n z : ℕ) := ∃ xs : List ℕ, xs.Nodup ∧
    (∀ k ∈ xs, (a ≤ k ∧ k < a+n) ∧ shortage k) ∧ xs.length=z

theorem roster {S : Finset ℕ} (C : Grid S) (a n : ℕ) :
    support a n (part S a n).card := by
  refine ⟨(part S a n).toList.map (fun i => a+i),?_,?_,by simp⟩
  · exact (part S a n).nodup_toList.map (fun _ _ h => Nat.add_left_cancel h)
  intro k K
  obtain ⟨i,I,rfl⟩ := List.mem_map.mp K
  obtain ⟨D,H⟩ := mem_filter.mp (mem_toList.mp I)
  exact ⟨⟨Nat.le_add_right _ _,Nat.add_lt_add_left (mem_range.mp D) _⟩,
    (size_iff _).mpr (C.missing _ H)⟩

theorem count (a n : ℕ) : ∃ z, support a n z ∧
    n/P*assured ≤ z ∧ n*assured≤P*(z+825) := by
  obtain ⟨S,G,V⟩ := priced
  have X := circular G.small a n
  have Y := V a n
  rw [G.amount] at X Y
  exact ⟨_,roster G _ _,X,Y⟩

def threshold : ℕ := 981793567502572060797448
def wins (n z : ℕ) := 61890312227474923184*n < 10^21*z

theorem high (n z : ℕ) (L : threshold ≤ n) (V : n*assured ≤ P*(z+831)) : wins n z := by
  unfold wins
  unfold threshold at L
  unfold P assured at V
  omega

theorem uniform (a n : ℕ) (L : threshold ≤ n) : ∃ z, support a n z ∧ wins n z := by
  obtain ⟨z,S,_,V⟩ := count a n
  exact ⟨z,S,high n z L (V.trans (Nat.mul_le_mul_left _ (by omega)))⟩

theorem ordinary (n : ℕ) (L : 2^149 ≤ n) : ∃ z, support 0 n z ∧ wins n z := by
  refine ⟨(losingBelow n).card,?_,ordinary_bound L⟩
  refine ⟨(losingBelow n).toList,nodup_toList _,?_,length_toList _⟩
  intro k K
  obtain ⟨M,H⟩ := mem_filter.mp (mem_toList.mp K)
  exact ⟨⟨Nat.zero_le _,by rw [zero_add];exact mem_range.mp M⟩,(size_iff _).mpr H⟩
end Fragments


namespace Fragments

abbrev A : ℤ := 61890312227474923184
abbrev D0 : ℤ := 1000000000000000000000
abbrev cut : ℤ := 981793567502572060797448
abbrev mass : ℤ := 598566371486443418719064
abbrev grid : ℤ := 9671406556917033397649408
abbrev gap : ℤ := 8185976273242389036924928

theorem interval (a n : ℕ) :
    ∃ z : ℕ, support a n z ∧ ((n/P:ℕ):ℤ)*mass ≤ (z:ℤ) ∧
      (n:ℤ)*mass ≤ grid*((z:ℤ)+831) := by
  obtain ⟨z,H,F,Q⟩ := count a n
  have Y : n*assured≤P*(z+831) := Q.trans (Nat.mul_le_mul_left _ (by omega))
  refine ⟨z,H,?_,?_⟩
  · have Z := Int.ofNat_le.mpr F
    rw [Nat.cast_mul] at Z
    exact Z
  · have Z := Int.ofNat_le.mpr Y
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add] at Z
    exact Z

theorem sufficient (n z : ℕ) (V : (n:ℤ)*mass≤grid*((z:ℤ)+831))
    (W : grid*831*D0 < (n:ℤ)*gap) : A*(n:ℤ)<D0*(z:ℤ) := by
  unfold A D0
  unfold grid mass at V
  unfold grid D0 gap at W
  omega

theorem charge_iff (n : ℕ) : grid*831*D0 < (n:ℤ)*gap ↔ cut≤(n:ℤ) := by
  unfold grid D0 gap cut
  omega

theorem beyond (a n : ℕ) (H : cut ≤ (n:ℤ)) :
    ∃ z : ℕ, support a n z ∧ A*(n:ℤ)<D0*z := by
  obtain ⟨z,W,_,L⟩ := interval a n
  exact ⟨z,W,sufficient _ _ L ((charge_iff n).mpr H)⟩

theorem initial (n : ℕ) (H : 2^149≤n) :
    ∃ z : ℕ, support 0 n z ∧ A*(n:ℤ)<D0*z := by
  obtain ⟨z,W,L⟩ := ordinary n H
  unfold wins at L
  refine ⟨z,W,?_⟩
  unfold A D0
  omega
end Fragments


namespace Fragments

theorem arithmetic :
    grid=(↑(2^83:ℕ):ℤ) ∧ mass*D0=grid*A+gap := by decide +kernel

theorem last :
    cut < 1000000000000000000000000 ∧
    (1000000000000000000000000:ℤ) < (↑(2^80:ℕ):ℤ) := by decide +kernel

end Fragments
