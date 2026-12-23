import Base

namespace Mirrors
open MirrorResidue

variable {c : Nat → Nat}

private theorem difference (h : Good c) {x y t a : Nat}
    (hx : 0 < x) (hy : 0 < y) (ht : x+y = t) (ht' : t ≤ 545)
    (p : c x = a) (q : c y = a) : c t ≠ a := by
  intro r
  exact h x y hx hy (by omega) (p.trans q.symm) (by rw [ht,p,r])

/-- The first 273 positions fix the color of 364 under a budget of two
breaks. The hard case is color 4. It forces both 83 and 99 to break. -/
theorem force364 (h : Good c) (hs : Six c) (l : SameLow c) (b : AtMostTwo c) :
    c 364 = 0 := by
  have v (i a : Nat) (p : 0 < i) (q : i ≤ 273) (r : entry i = a) : c i = a :=
    (l i p q).trans r
  have h1 : c 364 ≠ 1 := difference h (x:=96) (y:=268) (by decide) (by decide) rfl
    (by decide) (v _ _ (by decide) (by decide) rfl) (v _ _ (by decide) (by decide) rfl)
  have h2 : c 364 ≠ 2 := difference h (x:=152) (y:=212) (by decide) (by decide) rfl
    (by decide) (v _ _ (by decide) (by decide) rfl) (v _ _ (by decide) (by decide) rfl)
  have h3 : c 364 ≠ 3 := difference h (x:=95) (y:=269) (by decide) (by decide) rfl
    (by decide) (v _ _ (by decide) (by decide) rfl) (v _ _ (by decide) (by decide) rfl)
  have h4 : c 364 ≠ 4 := by
    intro u
    have e83 := v 83 4 (by decide) (by decide) rfl
    have e99 := v 99 4 (by decide) (by decide) rfl
    have b83 : Break c 83 := ⟨by decide,by decide,
      h 99 364 (by decide) (by decide) (by decide) (e99.trans u.symm) ∘
      (fun a => e99.trans (e83.symm.trans a))⟩
    have b99 : Break c 99 := ⟨by decide,by decide,
      h 83 364 (by decide) (by decide) (by decide) (e83.trans u.symm) ∘
      (fun a => e83.trans (e99.symm.trans a))⟩
    have := b _ _ _ (forced h) b83 b99
    omega
  have h5 : c 364 ≠ 5 := difference h (x:=182) (y:=182) (by decide) (by decide) rfl
    (by decide) (v _ _ (by decide) (by decide) rfl) (v _ _ (by decide) (by decide) rfl)
  have := hs 364 (by decide) (by decide)
  omega

theorem force207 (h : Good c) (hs : Six c) (l : SameLow c) (b : AtMostTwo c) :
    Break c 207 :=
  three_sites h ((l 25 (by decide) (by decide)).trans
    (l 207 (by decide) (by decide)).symm)
    ((l 25 (by decide) (by decide)).trans (force364 h hs l b).symm)

theorem force339 (h : Good c) (hs : Six c) (l : SameLow c) (b : AtMostTwo c) :
    c 339 = 3 := by
  have v (i a : Nat) (p : 0 < i) (q : i ≤ 273) (r : entry i = a) : c i = a :=
    (l i p q).trans r
  have h0 : c 339 ≠ 0 := fun e => (force207 h hs l b).2.2
    ((v 207 0 (by decide) (by decide) rfl).trans e.symm)
  have h1 : c 339 ≠ 1 := difference h (x:=92) (y:=247) (by decide) (by decide) rfl
    (by decide) (v _ _ (by decide) (by decide) rfl) (v _ _ (by decide) (by decide) rfl)
  have h2 : c 339 ≠ 2 := difference h (x:=112) (y:=227) (by decide) (by decide) rfl
    (by decide) (v _ _ (by decide) (by decide) rfl) (v _ _ (by decide) (by decide) rfl)
  have h4 : c 339 ≠ 4 := difference h (x:=91) (y:=248) (by decide) (by decide) rfl
    (by decide) (v _ _ (by decide) (by decide) rfl) (v _ _ (by decide) (by decide) rfl)
  have h5 : c 339 ≠ 5 := difference h (x:=121) (y:=218) (by decide) (by decide) rfl
    (by decide) (v _ _ (by decide) (by decide) rfl) (v _ _ (by decide) (by decide) rfl)
  have := hs 339 (by decide) (by decide)
  omega

theorem one_le_two (ho : AtMostOne c) : AtMostTwo c :=
  fun _ _ _ i j _ => Or.inl (ho _ _ i j)

/-- No side message of any size can make a one-break extension with this prefix. -/
theorem no_advice {Msg : Type} (choose : Msg → Nat → Nat) (msg : Msg)
    (h : Good (choose msg)) (hs : Six (choose msg)) (l : SameLow (choose msg)) :
    ¬ AtMostOne (choose msg) := by
  intro ho
  have := ho _ _ (forced h) (force207 h hs l (one_le_two ho))
  omega

/-- A decoder using just the prefix. It does not consult the hidden half. -/
def decode (low : Nat → Nat) (i : Nat) :=
  if i ≤ 273 then low i else if i = 364 then 0 else if i = 339 then 3 else low (546-i)

theorem recover (h : Good c) (hs : Six c) (l : SameLow c) (b : AtMostTwo c)
    (i : Nat) (hi : 0 < i) (hu : i ≤ 545) : c i = decode c i := by
  unfold decode
  split
  · rfl
  split
  · subst i
    exact force364 h hs l b
  split
  · subst i
    exact force339 h hs l b
  apply Classical.byContradiction
  intro eq
  have bad : Break c (546-i) :=
    ⟨by omega, by omega, by rw [show 546-(546-i)=i by omega]; exact Ne.symm eq⟩
  have := b _ _ _ (forced h) (force207 h hs l b) bad
  omega

theorem unique_completion (h : Good c) (hs : Six c) (l : SameLow c) (b : AtMostTwo c)
    (i : Nat) (hi : 0 < i) (hu : i ≤ 545) : c i = entry i := by
  rw [recover h hs l b i hi hu, recover valid_entry six_entry (fun _ _ _ => rfl) two_suffice i hi hu]
  unfold decode
  split
  · exact l _ hi (by omega)
  split
  · rfl
  split
  · rfl
  exact l _ (by omega) (by omega)

theorem fixed_prefix_minimum :
    (∃ d, Good d ∧ Six d ∧ SameLow d ∧ AtMostTwo d) ∧
    ¬ ∃ d, Good d ∧ Six d ∧ SameLow d ∧ AtMostOne d := by
  refine ⟨⟨entry, valid_entry, six_entry, fun _ _ _ => rfl, two_suffice⟩, ?_⟩
  rintro ⟨d,hd,sd,ld,od⟩
  exact no_advice (fun _ : Unit => d) () hd sd ld od

end Mirrors
