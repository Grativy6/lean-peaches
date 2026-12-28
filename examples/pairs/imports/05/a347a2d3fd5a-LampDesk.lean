import Middle
import BeforeOne

namespace Lamps
open BeforeOne

structure Plan where
  first : Nat → Word
  pick : Word → Nat
  ask : Nat → Nat → Bool

def reply (p : Plan) (i : Nat) := p.ask (p.pick (p.first i)) i

/- The record for singleton i fixes the last question. Any world matching
   the early pattern will see the same question. Positions beyond the
   word are constant false, so they carry no observations. -/
def lamps {n : Nat} (p : Plan) (i : Fin n) : Option Nat → Fin n → Bool
  | none, j => p.ask (p.pick (p.first i)) j
  | some k, j => (p.first j)[k]?.getD false

def earns {n : Nat} (p : Plan) (i : Fin n) :=
  CountOne (Fits (lamps p i) (pattern (lamps p i) i))
def correct (n : Nat) (p : Plan) := ∀ i : Fin n, earns p i
def safe (n : Nat) (p : Plan) :=
  (∀ i, i<n → (∃ k, litAt (p.first i) k) ∨ reply p i=true) ∧
  ∀ i j, i<n → j<n → i≠j → below (p.first j) (p.first i) →
    reply p i=false ∧ p.ask (p.pick (p.first i)) j=true
def valid (n d q : Nat) (p : Plan) :=
  (∀ i, i<n → (p.first i).length=d) ∧ (∀ x, p.pick x<q) ∧ correct n p
def allows (n d q : Nat) := ∃ p, valid n d q p

variable {n d q : Nat} {p : Plan}

theorem receipt (i : Fin n) (C : earns p i) :
    Receipt (lamps p i) (pattern (lamps p i) i) i := by
  obtain ⟨y,N⟩ := (count_fixes_name _ _).mp C
  have E := (N.2 _ (solo_fits _ _) i).mp rfl
  exact (receipt_iff _ _ _).mp (E.symm ▸ N)

theorem necessary (C : correct n p) : safe n p := by
  constructor
  · intro i I
    obtain ⟨(_|k),H⟩ := (receipt ⟨i,I⟩ (C _)).1
    · exact .inr H
    · exact .inl ⟨k,H⟩
  · intro i j I J ne B
    have D : (⟨j,J⟩ : Fin n)≠⟨i,I⟩ := fun E => ne (congrArg Fin.val E.symm)
    obtain ⟨(_|k),A,H⟩ := (receipt ⟨i,I⟩ (C _)).2.2 _ D
    · exact ⟨A,H⟩
    · exact False.elim (Bool.noConfusion (A.symm.trans (B k H)))

theorem sufficient (G : safe n p) : correct n p := by
  intro i
  apply Names.count (x:=i)
  apply (receipt_iff _ _ _).mpr
  refine ⟨?_,fun _ => rfl,?_⟩
  · rcases G.1 _ i.isLt with ⟨k,H⟩|H
    · exact ⟨some k,H⟩
    · exact ⟨none,H⟩
  · intro j N
    classical
    by_cases h : below (p.first j) (p.first i)
    · exact ⟨none,G.2 _ _ i.isLt j.isLt (by omega) h⟩
    · unfold below at h
      obtain ⟨k,E⟩ := Classical.not_forall.mp h
      have V : litAt (p.first j) k := Classical.byContradiction (fun F => E (fun A => (F A).elim))
      have W : ¬litAt (p.first i) k := fun A => E (fun _ => A)
      exact ⟨some k,Bool.eq_false_iff.mpr W,V⟩

theorem injective (G : safe n p) {i j : Nat} (I : i<n) (J : j<n)
    (E : p.first i=p.first j) : i=j := by
  apply Decidable.byContradiction
  intro ne
  have A := (G.2 i j I J ne (by rw [E]; exact fun _ h => h)).2
  have B := (G.2 j i J I (Ne.symm ne) (by rw [E]; exact fun _ h => h)).1
  rw [E] at A
  exact Bool.noConfusion (B.symm.trans A)

def rows (n : Nat) (p : Plan) := (List.range n).map p.first
def atRow (n : Nat) (p : Plan) (x : Word) := (rows n p).idxOf x

theorem count (n : Nat) (p : Plan) : (rows n p).length=n := by simp [rows]

theorem unique_rows (G : safe n p) : (rows n p).Nodup := by
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ List.nodup_range
  exact fun I J N E => N (injective G (List.mem_range.mp I) (List.mem_range.mp J) E)

theorem get {x : Word} (M : x∈rows n p) :
    atRow n p x < n ∧ p.first (atRow n p x) = x := by
  have I := List.idxOf_lt_length_iff.mpr M
  have E := List.getElem_idxOf I
  constructor
  · rwa [count] at I
  · unfold rows at I E
    rw [List.getElem_map,List.getElem_range] at E
    exact E

theorem bridge {x y : Word} (G : safe n p) (X : x∈rows n p) (Y : y∈rows n p)
    (B : below x y) (N : x≠y) :
    p.ask (p.pick y) (atRow n p y)=false ∧ p.ask (p.pick y) (atRow n p x)=true := by
  obtain ⟨I,E⟩ := get X
  obtain ⟨J,F⟩ := get Y
  have ne : atRow n p y ≠ atRow n p x := fun h =>
    N (E.symm.trans ((congrArg p.first h.symm).trans F))
  have A := G.2 _ _ J I ne (by rw [E,F];exact B)
  unfold reply at A
  rwa [F] at A

def paint (n : Nat) (p : Plan) (q : Nat) (x : Word) :=
  if p.ask (p.pick x) (atRow n p x) then q else p.pick x

theorem upper (P : valid n d q p) : n ≤ seats d q := by
  obtain ⟨L,B,C⟩ := P
  have G := necessary C
  have W : ∀ x∈rows n p, List.length x=d := by
    intro x M
    rw [←(get M).2]
    exact L _ (get M).1
  rw [←count n p]
  apply color_bound (paint n p q) (unique_rows G) W
  · intro x _
    have := B x
    unfold paint
    split <;> omega
  intro x X y Y U ne
  obtain ⟨A,D⟩ := bridge G X Y U ne
  unfold paint
  simp only [A,Bool.false_eq_true,ite_false]
  split
  · exact Nat.ne_of_gt (B y)
  · rename_i Z
    intro E
    rw [E] at Z
    exact Z D

theorem strict {x y : Word} (L : x.length=y.length) (B : below x y) :
    wt x < wt y ∨ x=y := by
  induction x generalizing y with
  | nil => right; symm; simpa using L.symm
  | cons a x ih =>
    cases y with
    | nil => simp at L
    | cons b y =>
      have K : a=true → b=true := B 0
      have t := ih (y:=y) (by simpa using L) (fun i => B (i+1))
      cases a <;> cases b
      · exact Or.imp (fun h => h) (congrArg (List.cons false)) t
      · left
        rw [wt,wt]
        rcases t with e|rfl <;> omega
      · exact False.elim (Bool.noConfusion (K rfl))
      · exact Or.imp Nat.succ_lt_succ (congrArg (List.cons true)) t

theorem nonempty (x : Word) (H : 0<wt x) : ∃ k,litAt x k := by
  induction x with
  | nil => exact (Nat.lt_irrefl 0 H).elim
  | cons a x ih =>
    cases a with
    | false =>
      obtain ⟨k,K⟩ := ih H
      exact ⟨k+1,K⟩
    | true => exact ⟨0,rfl⟩

def atSite (d q i : Nat) := (menu d q)[i]?.getD []
def selector (d q : Nat) (x : Word) := min (q-1) (wt x-low d q-1)

def survey (d q : Nat) : Plan where
  first := atSite d q
  pick := selector d q
  ask j i := decide (wt (atSite d q i) ≤ low d q+j)

theorem inside (H : n≤seats d q) {i : Nat} (I : i<n) :
    (atSite d q i).length=d ∧ layer d q (atSite d q i) := by
  rw [total] at H
  have L : i<(menu d q).length := by omega
  rw [atSite,List.getElem?_eq_getElem L]
  exact menu_in.mp (List.getElem_mem L)

theorem apart (H : n≤seats d q) {i j : Nat} (I : i<n) (J : j<n) (N : i≠j) :
    atSite d q i≠atSite d q j := by
  rw [total] at H
  rw [atSite,atSite,List.getElem?_eq_getElem (show i<(menu d q).length by omega),
    List.getElem?_eq_getElem (show j<(menu d q).length by omega)]
  exact fun e => N ((clean d q).getElem_inj.mp e)

theorem build (Q : 0<q) (H : n≤seats d q) : valid n d q (survey d q) := by
  refine ⟨fun _ I => (inside H I).1,?_,sufficient ?_⟩
  · intro x; simp only [survey,selector]; omega
  constructor
  · intro i _
    by_cases e : wt (atSite d q i)=0
    · right
      simp [reply,survey,e]
    · exact Or.inl (nonempty _ (Nat.pos_of_ne_zero e))
  · intro i j I J N B
    obtain ⟨L,U⟩ := inside H I
    obtain ⟨K,V⟩ := inside H J
    have W := (strict (K.trans L.symm) B).resolve_right (apart H J I (Ne.symm N))
    unfold layer at U V
    simp only [reply,survey,selector,decide_eq_false_iff_not,decide_eq_true_eq]
    omega

theorem capacity (n d q : Nat) (P : 0<q) : allows n d q ↔ n ≤ seats d q := by
  exact ⟨fun ⟨_,H⟩ => upper H, fun H => ⟨_,build P H⟩⟩

theorem full_iff (d q : Nat) (P : 0<q) : allows (2^d) d q ↔ d≤q :=
  (capacity _ _ _ P).trans (all_seats d q)

end Lamps
