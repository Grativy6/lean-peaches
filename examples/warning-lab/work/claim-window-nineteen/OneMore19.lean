import TwoRoutes
namespace Window.Nineteen
open Window.Fold Window.PrimeBand Window.Growing Window.K

set_option exponentiation.threshold 2000
set_option maxRecDepth 10000

theorem starts (i : ℕ) (e : curve.read i ≡ view 1031 [ZMOD 19]) :
    i%19=west.a ∨ i%19=east.a := by
  have tab : ∀ r : Fin 19, curve.read r.val ≡ view 1031 [ZMOD 19] →
      r.val=west.a ∨ r.val=east.a := by decide +kernel
  apply tab ⟨i%19,Nat.mod_lt _ (by decide)⟩
  have h := Int.natCast_modEq_iff.mpr (Nat.mod_modEq i 19)
  exact (curve.stable h).trans e

theorem one_more (d n : ℕ) : matchesAt d n ↔
    n ≡ west.row d [MOD 19^(d+2)] ∨ n ≡ east.row d [MOD 19^(d+2)] := by
  rw [matchesAt,←scaled,Route.local_words,Route.local_words]
  have special : 1031%342=5 := by decide
  constructor
  · intro e
    have loc := address (by omega) (by decide) e
    have form : 5+19*(n/19)=n := by rw [←loc,Nat.mod_add_div]
    rw [←form,at_five,unpack special,unscale (d+1)] at e
    rcases starts _ (e.of_dvd (dvd_pow_self _ (Nat.succ_ne_zero d))) with a|a
    · exact .inl ⟨_,form.symm,a,e⟩
    · exact .inr ⟨_,form.symm,a,e⟩
  · rintro (⟨i,rfl,_,h⟩|⟨i,rfl,_,h⟩) <;>
      rw [at_five,unpack special,unscale (d+1)] <;> exact h

theorem Route.down (r : Route) {d k : ℕ} (le : d≤k) :
    r.row k ≡ r.row d [MOD 19^(d+2)] := by
  obtain ⟨i,a,h,g⟩ := (r.local_words k _).mp (Nat.ModEq.refl _)
  exact (r.local_words d _).mpr ⟨i,a,h,g.of_dvd (pow_dvd_pow _ (Nat.succ_le_succ le))⟩

theorem Route.initial (r : Route) (d : ℕ) : r.row d%361=5+19*r.a := by
  obtain ⟨i,h,v,_⟩ := (r.local_words d _).mp (Nat.ModEq.refl _)
  omega

theorem different (d : ℕ) : west.row d≠east.row d := by
  intro h
  have v := west.initial d
  rw [h,east.initial] at v
  exact absurd v (by decide)

theorem Route.live (r : Route) (d : ℕ) : matchesAt d (r.row d) := by
  obtain ⟨i,h,v,e⟩ := (r.local_words d _).mp (Nat.ModEq.refl _)
  rw [matchesAt,←scaled,h,at_five,unpack (by decide : 1031%342=5),unscale (d+1)]
  exact e

theorem thirty_eight (d : ℕ) : tally (19^(d+3)) (matchesAt d)=38 := by
  let U := fun i => i=west.row d ∨ i=east.row d
  have num : tally (19^(d+2)) U=2 := by
    rw [show tally (19^(d+2)) U= _ from
        separate _ (fun i => i=west.row d) (fun i => i=east.row d)
          (by rintro i rfl;exact different d),only_one (west.row_small _),
          only_one (east.row_small _)]
  have eq (x : ℕ) : matchesAt d x ↔ U (x%19^(d+2)) := by
    simp only [one_more,Nat.ModEq,Nat.mod_eq_of_lt (west.row_small d),
      Nat.mod_eq_of_lt (east.row_small d),U]
  rw [pow_succ _ (d+2),same_tally (Q:=fun x => U (x%19^(d+2))) (fun i _ => eq i),
    by_digit _ _ (by positivity) U,num]

end Window.Nineteen
