import Ceiling

/-! Reverse the transport as well. Every short grid window on which
the finite exclusion search relies can occur at every larger length. -/
namespace SevenCounters
open Finset Seven BinarySlices.Ticket LostDigits

theorem expand {m b : ℕ} (big : 16 ≤ m) (per : m%7 = 2) (i : Model) (endB : b ≤ 65) :
    ∃ a, a%7 = b%7 ∧ ∀ j < 5, (a+j ∈ row m i ↔ b+j ∈ row 16 i) := by
  by_cases same : m = 16
  · subst m; exact ⟨b,rfl,fun _ _ => Iff.rfl⟩
  by_cases far : 64 ≤ b+4
  · refine ⟨b + 4*m - 64,by omega,?_⟩
    intro j hj
    fin_cases i <;> norm_num [present,left,right] at * <;> omega
  by_cases nearL : b ≤ left 16 i ∧ left 16 i ≤ b+4
  · refine ⟨b + left m i - left 16 i,?_,?_⟩
    · fin_cases i <;> norm_num [left] at * <;> omega
    intro j hj
    fin_cases i <;> norm_num [present,left,right] at * <;> omega
  by_cases nearR : b ≤ right 16 i ∧ right 16 i ≤ b+4
  · refine ⟨b + right m i - right 16 i,?_,?_⟩
    · fin_cases i <;> norm_num [right,left] at * <;> omega
    intro j hj
    fin_cases i <;> norm_num [present,left,right] at * <;> omega
  refine ⟨7+b%7,by omega,?_⟩
  intro j hj
  fin_cases i <;> norm_num [present,left,right] at * <;> omega

theorem build {m b n : ℕ} (big : 16 ≤ m) (per : m%7 = 2) (i : Model)
    (endB : b ≤ 65) (small : n ≤ 5) (amount : (extra i b n).card ≤ 3) :
    ∃ t, stretch 3 (row m i) t ∧ t.card + (extra i b n).card = 4*m ∧
      ∀ w, report w t + points i b n w = report w (full m) := by
  obtain ⟨a,same,h⟩ := expand big per i endB
  let gone := (extra i b n).image (a + ·)
  let t := row m i \ gone
  have spec (x : ℕ) : x ∈ gone ↔ x ∈ row m i ∧ a ≤ x ∧ x < a+n := by
    constructor
    · intro mem
      obtain ⟨j,e,rfl⟩ := mem_image.mp mem
      obtain ⟨low,here⟩ := in_window.mp e
      exact ⟨(h j (by omega)).mpr here,by omega,by omega⟩
    rintro ⟨here,lo,hi⟩
    have inside : a+(x-a) ∈ row m i := by rwa [Nat.add_sub_of_le lo]
    exact mem_image.mpr ⟨x-a,in_window.mpr ⟨by omega,(h _ (by omega)).mp inside⟩,by omega⟩
  have sub : gone ⊆ row m i := fun x hx => ((spec x).mp hx).1
  have lost : row m i \ t = gone := by
    ext x
    simp only [t,mem_sdiff]
    exact ⟨fun h => by by_contra bad; exact h.2 ⟨h.1,bad⟩,
      fun h => ⟨sub h,fun c => c.2 h⟩⟩
  have card : gone.card = (extra i b n).card :=
    card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e)
  refine ⟨t,⟨⟨sdiff_subset,by rwa [lost,card]⟩,?_⟩,?_,?_⟩
  · rw [lost]
    intro p q hp hq x hx l r mem
    have low := (spec _).mp hp
    have high := (spec _).mp hq
    exact (mem_sdiff.mp mem).2 ((spec x).mpr ⟨hx,by omega,by omega⟩)
  · have eq := card_le_card sub
    unfold t
    rw [card_sdiff_of_subset sub,←card,Nat.sub_add_cancel eq,valid_size big]
  intro w
  have all := balance (by omega : 2 ≤ m) i (fun x => w (x%7))
  change report w (row m i) + base m i w = report w (full m) at all
  rw [fixed_base big per] at all
  have bill := sum_sdiff (f:=fun x => w (x%7)) sub
  change report w t + report w gone = report w (row m i) at bill
  have step (j : ℕ) : (a+j)%7 = (b+j)%7 := by omega
  have transfer : report w gone = ∑ j ∈ extra i b n, w ((b+j)%7) := by
    unfold report gone
    rw [sum_image (fun _ _ _ _ p => Nat.add_left_cancel p)]
    simp only [step]
  unfold points
  omega

theorem any_length {k : ℕ} (l : ℕ) {i : Model} {s : Finset ℕ}
    (cut : stretch 3 (row (2^(6*k+4)) i) s) :
    ∃ t, stretch 3 (row (2^(6*l+4)) i) t ∧
      4*2^(6*k+4)-s.card = 4*2^(6*l+4)-t.card ∧
      ∀ w, report w s + report w (full (2^(6*l+4))) =
        report w t + report w (full (2^(6*k+4))) := by
  obtain ⟨b,h,n,u,num,len,total⟩ := transfer_score (standard k).1 (standard k).2 cut
  obtain ⟨t,ok,len',total'⟩ := build (standard l).1 (standard l).2 i h u num
  refine ⟨t,ok,by omega,?_⟩
  intro w
  rw [←total w,←total' w]
  omega

/-- Any additive residue counter with any supplied function of the
cut length works at k exactly when it works at every other length. -/
def useful {T : Type} (tag : ℕ → T) (w : Weights) (q k : ℕ) :=
  CleanPeaches.CorpusReceipt.Decodes (fun x : Case k => tag (countLost x))
    who (fun x => report w x.val.2 % q)

theorem transfer_rule {T : Type} {tag : ℕ → T} {w : Weights} {q k l : ℕ}
    (ok : useful tag w q k) : useful tag w q l := by
  apply (CleanPeaches.CorpusReceipt.decodes_iff ..).mpr
  intro x y htag same
  obtain ⟨s,u,hx,a⟩ := any_length (k:=l) k x.property
  obtain ⟨t,v,hy,b⟩ := any_length (k:=l) k y.property
  have key : tag (4*2^(6*k+4)-s.card) = tag (4*2^(6*k+4)-t.card) := by
    rw [←hx,←hy]
    exact htag
  have hits : report w s ≡ report w t [MOD q] := by
    apply Nat.ModEq.add_right_cancel' (report w (full (2^(6*l+4))))
    rw [←a w,←b w]
    exact Nat.ModEq.add_right _ same
  exact (CleanPeaches.CorpusReceipt.decodes_iff ..).mp ok
    ⟨(x.val.1,s),u⟩ ⟨(y.val.1,t),v⟩ key hits

theorem six_suffices {T : Type} (tag : ℕ → T) (w : Weights) (q k : ℕ) :
    useful tag w q k ↔ useful tag w q 0 := ⟨transfer_rule,transfer_rule⟩

#print axioms six_suffices
end SevenCounters
