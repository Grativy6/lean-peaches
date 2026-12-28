import DigitRecords

namespace SplitTicket
open Window.Prefix Window.K Window.Meters Window.Warning
set_option maxRecDepth 65536
set_option exponentiation.threshold 8192
set_option maxHeartbeats 5000000

def interval (d : ℕ) (m : Model) := m.d ≤ d && d ≤ m.thru
def pick (d : ℕ) :=
  (catalogue.find? (interval d)).getD (Model.mk 0 0 0 0 0 0 0)
def atRow (d : ℕ) := (pick d).row
def best (d : ℕ) := (pick d).h

theorem found {d : ℕ} (h : d≤184) :
    (pick d) ∈ catalogue ∧ (pick d).d ≤ d ∧ d ≤ (pick d).thru := by
  have reach : ∀ i ∈ List.range 185, (catalogue.find? (interval i)).isSome = true := by
    decide +kernel
  have e := reach d (List.mem_range.mpr (by omega))
  unfold pick
  cases H : catalogue.find? (interval d) with
  | none => rw [H] at e;contradiction
  | some z =>
    have a := List.mem_of_find?_eq_some H
    simp only [Option.getD]
    exact ⟨a,by simpa [interval] using List.find?_some H⟩

theorem quote_row {d : ℕ} (h : d≤184) :
    reads (atRow d) (best d) d ∧
    (∀ n, low n d → atRow d ≤ n) ∧
    ∀ a, (∃ n, reads n a d) ↔ a≤best d := by
  obtain ⟨m,l,r⟩ := found h
  exact exact_read (List.all_eq_true.mp checked _ m) l r

theorem restrict {a b d e n : ℕ} (v : reads n a d) (u : b≤a) (t : e≤d) :
    reads n b e := by
  obtain ⟨⟨p,g,div⟩,size,lt⟩ := v
  refine ⟨⟨p,g,Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow _ t).trans
    (Nat.dvd_of_mod_eq_zero div))⟩,u.trans size,lt.trans_le ?_⟩
  unfold roof
  exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left u _)) _

def allSplits (w : ℕ) := ∀ h d : ℕ,h+d≤w → ∃ n, reads n h d
theorem sharp (w : ℕ) : allSplits w ↔ w≤184 := by
  have ok : ∀ d ∈ List.range 185, 184 ≤ best d + d := by decide +kernel
  have bad : best 21=163 := by decide +kernel
  constructor
  · intro h
    by_contra! e
    have hi := ((quote_row (d:=21) (by decide)).2.2 164).mp (h _ _ (by omega))
    omega
  · intro h a d cap
    have x := ok d (List.mem_range.mpr (by omega))
    exact ((quote_row (d:=d) (by omega)).2.2 a).mpr (by omega)

def anchors : List ℕ := [0,20,41,66,91,113,133,154]
def samples : List ℕ := [19,40,65,90,112,132,153,166]
def serves (ns : List ℕ) := ∀ d, d≤166 → ∃ n ∈ ns, reads n (166-d) d

theorem eight_work : serves (samples.map atRow) := by
  have T : ∀ i ∈ List.range 167, ∃ j ∈ samples, i ≤ j ∧ 166-i ≤ best j := by decide +kernel
  intro d cap
  obtain ⟨j,m,u,v⟩ := T d (List.mem_range.mpr (by omega))
  have k : j≤184 := (by decide : ∀ j ∈ samples, j≤184) j m
  exact ⟨_,List.mem_map.mpr ⟨j,m,rfl⟩,restrict (quote_row k).1 v u⟩

theorem separated {n i j : ℕ} (a : i∈anchors) (b : j∈anchors)
    (l : reads n (166-i) i) (r : reads n (166-j) j) (lt : i<j) : False := by
  have O : ∀ x ∈ anchors, ∀ y ∈ anchors, x<y → best y<166-x := by decide +kernel
  have u : j≤184 := (by decide : ∀ y ∈ anchors,y≤184) j b
  exact (O _ a _ b lt).not_ge (((quote_row u).2.2 _).mp ⟨n,r.1,l.2⟩)

theorem needs {xs : List ℕ} (h : serves xs) : 8 ≤ xs.length := by
  have send : ∀ i, ∃ n, i∈anchors → n∈xs ∧ reads n (166-i) i := by
    intro i
    by_cases y : i∈anchors
    · obtain ⟨n,a,b⟩ := h i ((by decide : ∀ i∈anchors,i ≤ 166) _ y)
      exact ⟨n,fun _ => ⟨a,b⟩⟩
    · exact ⟨0,fun x => (y x).elim⟩
  choose f sent using send
  have price : anchors.toFinset.card≤xs.toFinset.card := by
    apply Finset.card_le_card_of_injOn f
    · intro i p
      exact List.mem_toFinset.mpr (sent i (List.mem_toFinset.mp p)).1
    · intro i a j b e
      have li := List.mem_toFinset.mp a
      have rj := List.mem_toFinset.mp b
      have l := (sent i li).2
      have r := (sent j rj).2
      rw [e] at l
      rcases lt_trichotomy i j with lt|u|gt
      · exact (separated li rj l r lt).elim
      · exact u
      · exact (separated rj li r l gt).elim
  exact (show 8 = anchors.toFinset.card by decide).le.trans (price.trans xs.toFinset_card_le)

theorem cover_price (z : ℕ) : (∃ ns,serves ns ∧ List.length ns≤z) ↔ 8≤z := by
  refine ⟨?_,fun h => ⟨_,eight_work,h⟩⟩
  rintro ⟨ns,u,v⟩
  exact (needs u).trans v

theorem span (n h d : ℕ) (cap : d≤166) (ok : reads n h d) : h+d≤198 := by
  have T : ∀ i ∈ List.range 167, best i+i ≤ 198 := by decide +kernel
  have u := T d (List.mem_range.mpr (by omega))
  have k := ((quote_row (d:=d) (by omega)).2.2 h).mp ⟨n,ok⟩
  omega

theorem longest : reads (atRow 104) 94 104 := by
  have H : best 104=94 := by decide +kernel
  exact H ▸ (quote_row (d:=104) (by decide)).1

end SplitTicket
