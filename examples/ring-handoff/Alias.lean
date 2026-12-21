import ShortCode

/- For an individual word the number of indistinguishable marks
   is the size of its subgroup of rotational symmetries. An honest
   receiver can keep *all* equally good boundary positions. -/
namespace Alias
open RingJob Selection Origin Slice Finset
variable {h f : ℕ} [NeZero h] {w : Word h}

def sym (w : Word h) := univ.filter (fun s => move w s=w)

omit [NeZero h] in
theorem fixes {s} : s∈sym w ↔ move w s=w := by simp [sym]

theorem origin (w : Word h) : 0∈sym w :=
  fixes.mpr (by funext i;simp [move])

theorem yes {s} (p : marked w) (g : s∈sym w) : w s=true := by
  have e := congrFun (fixes.mp g) 0
  simpa [move,p.1] using e

theorem diff {s t} (p : s∈sym w) (q : t∈sym w) : s-t ∈ sym w := by
  apply fixes.mpr
  have r : move w (-t)=w := by
    have t0 := congrArg (fun x => move x (-t)) (fixes.mp q)
    simp only [composition,add_neg_cancel] at t0
    exact t0.symm.trans (by funext i;simp [move])
  rw [sub_eq_add_neg,← composition,fixes.mp p,r]

/-- Any subset of positions closed under the symmetries splits
    into disjoint translates of sym w. -/
theorem divides (w : Word h) (A : Finset (Fin h))
    (closed : ∀ s ∈ sym w, ∀ i ∈ A, s+i∈A) :
    (sym w).card ∣ A.card := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases empty : A=∅
    · simp [empty]
    obtain ⟨a,m⟩ := ne_empty_iff_nonempty.mp empty
    let C := (sym w).image (· + a)
    have u : C ⊆ A := image_subset_iff.mpr (fun s g => closed s g a m)
    have ne : C.Nonempty := ⟨_,mem_image.mpr ⟨_,origin w,rfl⟩⟩
    have v : ∀ s ∈ sym w, ∀ i ∈ A \ C, s+i∈A \ C := by
      intro s g i e
      obtain ⟨l,b⟩ := mem_sdiff.mp e
      refine mem_sdiff.mpr ⟨closed s g i l,?_⟩
      intro q
      obtain ⟨t,p,eq⟩ := mem_image.mp q
      apply b
      refine mem_image.mpr ⟨t-s,diff p g,?_⟩
      change t+a=s+i at eq
      rw [sub_add_eq_add_sub,eq,add_sub_cancel_left]
    have rest := ih _ (sdiff_ssubset u ne) v
    have k : C.card=(sym w).card := card_image_of_injective _ (add_left_injective a)
    have z := Nat.dvd_add rest (show (sym w).card∣C.card by rw [k])
    rwa [card_sdiff_add_card_eq_card u] at z

theorem bounded (w : Word h) : (sym w).card ∣ Nat.gcd h (changes w) := by
  apply Nat.dvd_gcd
  · have q := divides w univ (fun _ _ _ _ => mem_univ _)
    simpa using q
  · apply divides w (lit w)
    intro s e i p
    exact Slice.member.mpr ((congrFun (fixes.mp e) i).trans (Slice.member.mp p))

theorem free_iff (w : Word h) : free w ↔ (sym w).card=1 := by
  constructor
  · intro g
    refine card_eq_one.mpr ⟨0,?_⟩
    ext i
    rw [mem_singleton]
    exact ⟨fun p => g _ (fixes.mp p),fun e => e.symm ▸ origin w⟩
  intro e s q
  obtain ⟨a,p⟩ := card_eq_one.mp e
  have x := origin w
  have y := fixes.mpr q
  rw [p,mem_singleton] at x y
  exact y.trans x.symm

theorem translate {i} (p : best w i) :
    marks w=(sym w).image (· + i) := by
  ext j
  rw [Selection.member,mem_image]
  constructor
  · intro q
    refine ⟨j-i,fixes.mpr ?_,sub_add_cancel _ _⟩
    have e := congrArg (fun x => move x (-i)) (same_view q p)
    simp only [composition,add_neg_cancel] at e
    rw [sub_eq_add_neg,e]
    funext a
    simp [move]
  rintro ⟨s,g,rfl⟩
  exact (reroot _ _ _).mp (by rwa [fixes.mp g])

theorem multiplicity (p : marked w) : (marks w).card=(sym w).card := by
  rw [translate (picked p),card_image_of_injective _ (add_left_injective _)]

theorem alone {w : Word h} (p : marked w)
    (e : Nat.Coprime h (changes w)) : (marks w).card=1 := by
  rw [multiplicity p]
  exact Nat.eq_one_of_dvd_one (e.gcd_eq_one ▸ bounded w)

end Alias
