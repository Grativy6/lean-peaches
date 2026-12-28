import Unique

/-! A direct certificate for the two-break lower bound. The supplied 545
colors are Mirrors.entry. See CREDIT.md for the Ember record. -/
namespace NineReads
open Mirrors
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

abbrev Deck := List Nat
abbrev Paint := Nat → Nat
def allPaint (p : Paint → Prop) := ∀ c, p c
def existsPaint (p : Paint → Prop) := ∃ c, p c
def allDeck (p : Deck → Prop) := ∀ s, p s
def allN (p : Nat → Prop) := ∀ n, p n
def given (p q : Prop) := p → q
def both (p q : Prop) := p ∧ q
def either (p q : Prop) := p ∨ q
def deny (p : Prop) := ¬p
def iffP (p q : Prop) := p ↔ q
def eqN (a b : Nat) := a = b
def leN (a b : Nat) := a ≤ b
def different (a b : Nat) := a ≠ b
def color (i : Nat) := i < 6
def valid (i : Nat) := 0 < i ∧ i ≤ 545
def agrees (s : Deck) (c : Paint) := ∀ i ∈ s, c i = entry i
def observe (s : Deck) (i : Nat) := i ∈ s ∧ 0 < i ∧ i ≤ 273 ∧ i ≠ 182
def banned (s : Deck) (k : Nat) :=
  ∃ i j, observe s i ∧ observe s j ∧ entry i = k ∧ entry j = k ∧
    (i + 182 = j ∨ i + j = 182 ∨ i + j = 364)
def cost (s : Deck) := s.length
def nine := [24,25,44,70,91,112,138,158,207]
def code := entry
def legal (c : Paint) := Good c
def palette (c : Paint) := Six c
def low (c : Paint) := SameLow c
def mismatch (c : Paint) (i : Nat) := Break c i
def oneBreak (c : Paint) := AtMostOne c
def twoBreaks (c : Paint) := AtMostTwo c

def direct : Deck → Prop :=
  fun s => allN (fun a => allN (fun b =>
    given (both (color a) (both (color b) (different a b)))
      (either (banned s a) (banned s b))))

def fixedPrefix : Paint → Prop :=
  fun c => both (legal c) (both (palette c) (low c))

def EntryLaw : Prop :=
  both (fixedPrefix code) (both (twoBreaks code)
    (allN (fun i => iffP (mismatch code i) (either (eqN i 182) (eqN i 207)))))

def UniqueLaw : Prop :=
  allPaint (fun c => given (fixedPrefix c) (given (twoBreaks c)
    (allN (fun i => given (valid i) (eqN (c i) (code i))))))

def MinimumLaw : Prop :=
  both (existsPaint (fun c => both (fixedPrefix c) (twoBreaks c)))
    (deny (existsPaint (fun c => both (fixedPrefix c) (oneBreak c))))

def ForceLaw : Prop :=
  allDeck (fun s => given (direct s) (allPaint (fun c =>
    given (both (legal c) (both (palette c) (agrees s c))) (deny (oneBreak c)))))

def PriceLaw : Prop :=
  allDeck (fun s => given (direct s) (leN 9 (cost s)))

def NineLaw : Prop :=
  both (direct nine) (eqN (cost nine) 9)

def SparseLaw : Prop :=
  allPaint (fun c => given (both (legal c) (both (palette c) (agrees nine c)))
    (deny (oneBreak c)))

theorem entry_law : EntryLaw := by
  exact ⟨⟨valid_entry, six_entry, fun _ _ _ => rfl⟩, two_suffice, exact_breaks⟩

theorem unique_law : UniqueLaw := by
  rintro c ⟨h, hs, lowH⟩ few i ⟨hi, hu⟩
  exact unique_completion h hs lowH few i hi hu

theorem minimum_law : MinimumLaw := by
  obtain ⟨⟨d, h, hs, l, t⟩, no⟩ := fixed_prefix_minimum
  refine ⟨⟨d, ⟨h, hs, l⟩, t⟩, ?_⟩
  rintro ⟨c, ⟨hc, sc, lc⟩, o⟩
  exact no ⟨c, hc, sc, lc, o⟩

/-- An equal-color difference rules out the gap color and the complementary
sum color. The same calculation works in reverse from a sum. -/
theorem rules_out {s : Deck} {c : Paint} (h : Good c) (o : AtMostOne c)
    (seen : agrees s c) {k : Nat} (b : banned s k) : c 182 ≠ k ∧ c 364 ≠ k := by
  obtain ⟨i,j,⟨mi,hi,ui,_⟩,⟨mj,hj,uj,nj⟩,ci,cj,d⟩ := b
  have pi : c i = k := (seen i mi).trans ci
  have pj : c j = k := (seen j mj).trans cj
  have mr : c (546-j) = k := by
    by_cases m : j = 273
    · rwa [show 546-j = j by omega]
    apply Classical.byContradiction
    intro e
    have t : Break c j := ⟨hj,by omega,fun q => e (q.symm.trans pj)⟩
    exact nj (o j 182 t (forced h))
  have gap (t u : Nat) (ht : 0 < t) (hu : u < 546) (e : i + t = u)
      (f : c u = k) : c t ≠ k := by
    intro g
    exact h i t hi ht (by omega) (pi.trans g.symm) (by rw [e,pi,f])
  have add (t u : Nat) (ht : t < 546) (hu : 0 < u) (e : i + u = t)
      (f : c u = k) : c t ≠ k := by
    intro g
    exact h i u hi hu (by omega) (pi.trans f.symm) (by rw [e,pi,g])
  rcases d with d|d|d
  · exact ⟨gap _ j (by decide) (by omega) d pj,
           add _ (546-j) (by decide) (by omega) (by omega) mr⟩
  · exact ⟨add _ j (by decide) hj d pj,
           gap _ (546-j) (by decide) (by omega) (by omega) mr⟩
  · exact ⟨gap _ (546-j) (by decide) (by omega) (by omega) mr,
           add _ j (by decide) hj d pj⟩

theorem force_law : ForceLaw := by
  rintro s d c ⟨h, hs, seen⟩ o
  have diff : c 182 ≠ c 364 := (forced h).2.2
  rcases d (c 182) (c 364)
      ⟨hs 182 (by decide) (by decide), hs 364 (by decide) (by decide), diff⟩ with b|b
  · exact (rules_out h o seen b).1 rfl
  · exact (rules_out h o seen b).2 rfl

def votes (s : Deck) (k : Nat) := (s.filter fun t => entry t == k).length

theorem spent (s : Deck) :
    votes s 0 + votes s 1 + votes s 2 + votes s 3 + votes s 4 + votes s 5 ≤ s.length := by
  induction s with
  | nil => decide
  | cons t s ih =>
    have step (k : Nat) : votes (t::s) k = votes s k + if entry t = k then 1 else 0 := by
      by_cases h : entry t = k <;> simp [votes,h]
    simp only [step,List.length_cons]
    generalize entry t = k
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 => simp <;> omega
    | k+6 => simp <;> omega

theorem same_slot {s : List Nat} {i j : Nat} (p : i ∈ s) (q : j ∈ s)
    (lt : s.length < 2) : i = j := by
  match s with
  | [] => simp at p
  | [a] => simp at p q; exact p.trans q.symm
  | _::_::_ => simp at lt; omega

theorem charge {s : Deck} {k : Nat} (b : banned s k) :
    1 ≤ votes s k ∧ (k = 4 ∨ 2 ≤ votes s k) := by
  obtain ⟨i,j,⟨mi,_,_,ni⟩,⟨mj,_,_,_⟩,ci,cj,d⟩ := b
  have fi : i ∈ (s.filter fun t => entry t == k) := List.mem_filter.mpr ⟨mi,by simp [ci]⟩
  have fj : j ∈ (s.filter fun t => entry t == k) := List.mem_filter.mpr ⟨mj,by simp [cj]⟩
  refine ⟨List.length_pos_of_mem fi, ?_⟩
  by_cases h : votes s k < 2
  · have := same_slot fi fj h
    have e : i = 91 := by omega
    left
    rw [← ci,e]
    rfl
  · exact Or.inr (by omega)

theorem price_law : PriceLaw := by
  intro s d
  have except : ∃ i : Nat, i < 6 ∧ ∀ j, j < 6 → j ≠ i → banned s j := by
    by_cases missing : ∃ i : Nat, i < 6 ∧ ¬banned s i
    · obtain ⟨i,hi,ok⟩ := missing
      refine ⟨i,hi,fun j hj n => ?_⟩
      exact (show banned s j ∨ banned s i from d j i ⟨hj,hi,n⟩).resolve_right ok
    · refine ⟨0,by decide,fun j hj _ => ?_⟩
      exact Classical.byContradiction (fun e => missing ⟨j,hj,e⟩)
  obtain ⟨i,hi,rest⟩ := except
  have h (j : Nat) (hj : j < 6) (hj' : j ≠ 4) : j = i ∨ 2 ≤ votes s j := by
    by_cases e : j = i
    · exact Or.inl e
    · exact Or.inr ((charge (rest j hj e)).2.resolve_left hj')
  have h4 : 4 = i ∨ 1 ≤ votes s 4 := by
    by_cases e : 4 = i
    · exact Or.inl e
    · exact Or.inr (charge (rest 4 (by decide) e)).1
  have h0 := h 0 (by decide) (by decide)
  have h1 := h 1 (by decide) (by decide)
  have h2 := h 2 (by decide) (by decide)
  have h3 := h 3 (by decide) (by decide)
  have h5 := h 5 (by decide) (by decide)
  have := spent s
  change 9 ≤ s.length
  omega

theorem nine_law : NineLaw := by
  have each (k : Nat) (h : k < 5) : banned nine k := by
    have e : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases e with e|e|e|e|e <;> subst k
    · exact ⟨25,207,by unfold observe nine; decide,by unfold observe nine; decide,rfl,rfl,by decide⟩
    · exact ⟨24,158,by unfold observe nine; decide,by unfold observe nine; decide,rfl,rfl,by decide⟩
    · exact ⟨70,112,by unfold observe nine; decide,by unfold observe nine; decide,rfl,rfl,by decide⟩
    · exact ⟨44,138,by unfold observe nine; decide,by unfold observe nine; decide,rfl,rfl,by decide⟩
    · exact ⟨91,91,by unfold observe nine; decide,by unfold observe nine; decide,rfl,rfl,by decide⟩
  refine ⟨?_,rfl⟩
  rintro a b ⟨ha,hb,d⟩
  unfold color at ha hb
  unfold different at d
  by_cases h : a < 5
  · exact Or.inl (each a h)
  · exact Or.inr (each b (by omega))

theorem sparse_law : SparseLaw := by
  exact force_law nine nine_law.1

end NineReads
