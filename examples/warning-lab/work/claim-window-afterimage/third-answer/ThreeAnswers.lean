import CountTable
noncomputable section
namespace Window.Spill
open Window.Addresses Window.K Window.Warning Window.Census Window.Cover Finset

variable {k m C : ℕ} {xs : List ℕ}

def NamesFuture (k : ℕ) (f : ℕ → Fin m) :=
  ∃ read : ℕ → Fin m → ℕ → ℕ, ∀ b j, read (seen k b) (f b) j=seen k (b+j)

def seven (k : ℕ) := k=11 ∨ k=14 ∨ k=29 ∨ k=46 ∨ k=27 ∨ k=91 ∨ k=123

def sufficient (m : ℕ) := ∃ f : ℕ → Fin m, ∀ k, seven k → NamesFuture k f

theorem NamesFuture.edge {f : ℕ → Fin m} (ok : NamesFuture k f)
    {x y : ℕ} (same : seen k x=seen k y) (apart : seen k (x+1)≠seen k (y+1)) :
    (f x).val ≠ (f y).val := by
  obtain ⟨read,R⟩ := ok
  intro eq
  apply apart
  rw [←R,←R,same,Fin.ext eq]

theorem three_edges {f : ℕ → Fin m}
    (a : NamesFuture 11 f) (b : NamesFuture 14 f) (c : NamesFuture 46 f) :
    (f 9).val≠(f 10).val ∧ (f 10).val≠(f 11).val ∧ (f 9).val≠(f 11).val := by
  refine ⟨a.edge ?_ ?_,b.edge ?_ ?_,c.edge ?_ ?_⟩
  · rw [rows11,rows11]; decide
  · rw [rows11,rows11]; decide
  · rw [rows14,rows14]; decide
  · rw [rows14,rows14]; decide
  · rw [rows46,rows46]; decide
  · rw [rows46,rows46]; decide

theorem at_least_three (ok : sufficient m) : 3≤m := by
  obtain ⟨f,g⟩ := ok
  obtain ⟨x,y,z⟩ := three_edges (g 11 (by unfold seven;decide))
    (g 14 (by unfold seven;decide)) (g 46 (by unfold seven;decide))
  have a := (f 9).isLt
  have b := (f 10).isLt
  have c := (f 11).isLt
  omega

def findAt (xs : List ℕ) (p n r : ℕ) :=
  ((List.range xs.length).find? fun i =>
    decide (xs[i]?.getD 0=n ∧ i%p=r)).getD xs.length

def passes (xs : List ℕ) (C p : ℕ) : Bool :=
  (List.range xs.length).all fun i =>
    decide (xs[i]?.getD 0≠C ∧ findAt xs p (xs[i]?.getD 0) (i%p)=i)

theorem locate {f : ℕ → Fin m} {p : ℕ} (meter : RowTable k xs C)
    (ok : passes xs C p=true) (tag : ∀ b, (f b).val=b%p) : NamesFuture k f := by
  let stop (n r : ℕ) := if n=C then xs.length else findAt xs p n r
  have whereAt (b : ℕ) : stop (seen k b) (f b).val=min b xs.length := by
    rw [meter,tag]
    by_cases h : b<xs.length
    · have good := of_decide_eq_true ((List.all_eq_true.mp ok) b (List.mem_range.mpr h))
      rw [ite_eq_left h,min_eq_left h.le]
      unfold stop;rw [ite_eq_right good.1,good.2]
    rw [ite_eq_right h,min_eq_right (by omega)]
    simp [stop]
  refine ⟨fun n f j => seen k (stop n f.val+j),?_⟩
  intro b j
  dsimp only
  rw [whereAt]
  rcases le_total b xs.length with early|late
  · rw [min_eq_left early]
  rw [min_eq_right late,meter,meter]
  split_ifs <;> first | rfl | omega

theorem shared_clock (enough : 3≤m) : sufficient m := by
  refine ⟨fun b => ⟨b%3,by omega⟩,?_⟩
  intro k h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact locate (p:=3) rows11 (by decide +kernel) (fun _ => rfl)
  · exact locate (p:=3) rows14 (by decide +kernel) (fun _ => rfl)
  · exact locate (p:=3) rows29 (by decide +kernel) (fun _ => rfl)
  · exact locate (p:=3) rows46 (by decide +kernel) (fun _ => rfl)
  · exact locate (p:=3) rows27 (by decide +kernel) (fun _ => rfl)
  · exact locate (p:=3) rows91 (by decide +kernel) (fun _ => rfl)
  · exact locate (p:=3) rows123 (by decide +kernel) (fun _ => rfl)

theorem exact_width (m : ℕ) : sufficient m ↔ 3≤m :=
  ⟨at_least_three,shared_clock⟩

theorem two_bits (b : ℕ) : sufficient (2^b) ↔ 2≤b := by
  rw [exact_width]
  constructor
  · intro ge
    by_contra! bad
    interval_cases b <;> contradiction
  exact fun ge => le_trans (show 3≤2^2 by decide) (Nat.pow_le_pow_right (by decide) ge)

end Window.Spill
