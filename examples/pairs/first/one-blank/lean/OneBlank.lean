import EarnedShelf
import WhoGoesFirst

namespace OneBlank
open EarnedShelf.Gremlin WhoGoesFirst.Layers

def allN (p : Nat → Prop) := ∀ n, p n
def allType (p : Type → Prop) := ∀ A, p A
def allLists (A : Type) (p : List A → Prop) := ∀ r, p r
def allFlag (A : Type) (p : Profile A → Prop) := ∀ f, p f
def both (a b : Prop) := a ∧ b
def either (a b : Prop) := a ∨ b
def iffP (a b : Prop) := a ↔ b
def implies (a b : Prop) := a → b
def deny (p : Prop) := ¬p
def leN (a b : Nat) := a ≤ b
def eqN (a b : Nat) := a=b
def fee (n : Nat) := (n-6+8)/9
def possibleNo (n k : Nat) :=
  ∃ a seen, (∀ i ∈ seen, 1 ≤ i ∧ i ≤ n) ∧ seen.length ≤ k ∧ NoCert n a seen

def distinct (A : Type) (r : List A) := r.Nodup
def containsCore (A : Type) := @Keeps A
noncomputable def gain (A : Type) := @added A
def attainable (A : Type) (r : List A) (k c : Profile A) (n : Nat) :=
  ∃ a, Keeps r k a ∧ Keeps r a c ∧ added r a c = n

def allText (p : Text → Prop) := ∀ a, p a
def allChar (p : Char → Prop) := ∀ c, p c
def solo (a : Text) (i : Nat) := NoCert 15 a [i]
def mismatch (x : Char) := ∀ d, d < 9 → norm x ≠ pattern d
def blank (c : Char) := norm c = ' '
def page (c : Char) (i : Nat) := if i = 8 then c else if i < 8 then pattern i else pattern (i-8)
def hit (c : Char) := Occurs 15 (page c)
def independent (n : Nat) := attainable Bool [false,true] (fun _ => false) (fun _ => true) n
def joined (n : Nat) :=
  ∃ c : Char, ∃ a : Bool → Bool,
    (∀ i, a i = true ↔ hit c (if i then 8 else 0)) ∧
    added [false,true] a (fun _ => true) = n
def space := ' '
def underscore := '_'
def letter := 'x'
def punctuation := '!'

def BestLaw : Prop :=
allN (fun n => allN (fun k =>
  iffP (possibleNo n k) (leN (fee n) k)))

def RangeLaw : Prop :=
allType (fun A => allLists A (fun r => allFlag A (fun k => allFlag A (fun c =>
  implies (distinct A r) (implies (containsCore A r k c) (allN (fun n =>
    iffP (attainable A r k c n) (leN n (gain A r k c)))))))))

def SingleLaw : Prop :=
allText (fun a => allN (fun i =>
  iffP (solo a i) (both (eqN i 8) (mismatch (a 8)))))

def WindowLaw : Prop :=
allChar (fun c => allN (fun s =>
  iffP (hit c s) (both (blank c) (either (eqN s 0) (eqN s 8)))))

def IndependentLaw : Prop :=
allN (fun n => iffP (independent n) (leN n 2))

def JoinedLaw : Prop :=
allN (fun n => iffP (joined n) (either (eqN n 0) (eqN n 2)))

def GapLaw : Prop :=
both (independent 1) (deny (joined 1))

def BoundaryLaw : Prop :=
both (hit space 0) (both (hit punctuation 8)
  (both (deny (hit underscore 0)) (deny (hit letter 8))))

theorem best_law : BestLaw := by
  intro n k
  exact EarnedShelf.Gremlin.best_no_iff n k

theorem range_law : RangeLaw := by
  intro A r k c nd incl n
  exact WhoGoesFirst.Layers.exact_range nd incl n

theorem single_law : SingleLaw := by
  intro a i
  constructor
  · intro h
    have full := (no_iff (a:=a) (n:=15) (seen:=[i])).mp h
    obtain ⟨d,l,m,_⟩ := full 0 (by decide)
    obtain ⟨e,u,r,_⟩ := full 8 (by decide)
    have di := List.mem_singleton.mp m
    have ei := List.mem_singleton.mp r
    have key : i=8 := by omega
    refine ⟨key, ?_⟩
    intro t ht
    obtain ⟨j,_,marked,_,_,ne⟩ := full (8-t) (by omega)
    have loc := List.mem_singleton.mp marked
    have site : 8-t+j=8 := loc.trans key
    have index : j=t := by omega
    rw [site,index] at ne
    exact ne
  · rintro ⟨key,miss⟩
    unfold eqN at key
    subst i
    apply no_iff.mpr
    intro s hs
    refine ⟨8-s,by omega,?_⟩
    rw [Nat.add_sub_of_le (by omega : s≤8)]
    exact ⟨by simp,by decide,by decide,miss _ (by omega)⟩

theorem same_away (c k : Char) (i : Nat) (ne : i ≠ 8) :
    cell 15 (page c) i = cell 15 (page k) i := by
  simp [cell,page,ne]

theorem window_law : WindowLaw := by
  intro c s
  constructor
  · rintro ⟨bound,all⟩
    by_cases z : s=0
    · subst s
      exact ⟨all 8 (by decide),.inl rfl⟩
    by_cases e : s=8
    · subst s
      exact ⟨all 0 (by decide),.inr rfl⟩
    exfalso
    have witness : ∀ i : Fin 7, let j := i.val+1
        let d := if j=7 then 2 else 1
        cell 15 (page 'x') (j+d) ≠ pattern d := by decide +kernel
    let j : Fin 7 := ⟨s-1, by omega⟩
    have fail := witness j
    have eq : j.val+1=s := by unfold j; simp;omega
    dsimp only at fail
    rw [eq] at fail
    apply fail
    rw [same_away 'x' c _ (by split <;> omega)]
    exact all _ (by split <;> decide)
  · rintro ⟨b,cases'⟩
    have same (i : Nat) : cell 15 (page c) i = cell 15 (page ' ') i := by
      by_cases e : i=8
      · subst i
        exact b
      · exact same_away _ _ _ e
    have good : ∀ d : Fin 9,
        cell 15 (page ' ') (0+d.val) = pattern d.val ∧
        cell 15 (page ' ') (8+d.val) = pattern d.val := by decide +kernel
    unfold either eqN at cases'
    rcases cases' with rfl | rfl
    · exact ⟨by decide,fun d h => (same _).trans (good ⟨d,h⟩).1⟩
    · exact ⟨by decide,fun d h => (same _).trans (good ⟨d,h⟩).2⟩

theorem independent_law : IndependentLaw := by
  intro n
  have incl : Keeps [false,true] (fun _ => false) (fun _ => true) := fun _ _ _ => rfl
  exact exact_range (by decide : [false,true].Nodup) incl n

theorem joined_law : JoinedLaw := by
  intro n
  constructor
  · rintro ⟨c,a,hitAt,count⟩
    have left : a false = true ↔ blank c :=
      (hitAt false).trans ⟨fun h => ((window_law c 0).mp h).1,
        fun b => (window_law c 0).mpr ⟨b,Or.inl rfl⟩⟩
    have right : a true = true ↔ blank c :=
      (hitAt true).trans ⟨fun h => ((window_law c 8).mp h).1,
        fun b => (window_law c 8).mpr ⟨b,Or.inr rfl⟩⟩
    have eq := Bool.eq_iff_iff.mpr (left.trans right.symm)
    unfold added at count
    simp only [size,eq] at count
    cases e : a true
    · rw [e] at count
      exact Or.inr count.symm
    · rw [e] at count
      exact Or.inl count.symm
  · unfold either eqN
    rintro (rfl|rfl)
    · refine ⟨' ',fun _ => true,?_,rfl⟩
      intro i
      constructor
      · intro _
        cases i
        · exact (window_law _ _).mpr ⟨rfl,Or.inl rfl⟩
        · exact (window_law _ _).mpr ⟨rfl,Or.inr rfl⟩
      · intro _
        rfl
    · refine ⟨'x',fun _ => false,?_,rfl⟩
      intro i
      constructor
      · intro impossible
        contradiction
      · intro yes
        exact False.elim ((by decide : norm 'x' ≠ ' ') ((window_law _ _).mp yes).1)

theorem gap_law : GapLaw := by
  exact ⟨(independent_law _).mpr (by decide : 1≤2),fun h =>
    (by decide : ¬(1=0 ∨ 1=2)) ((joined_law _).mp h)⟩

theorem boundary_law : BoundaryLaw := by
  refine ⟨(window_law _ _).mpr ⟨rfl,.inl rfl⟩,(window_law _ _).mpr ⟨rfl,.inr rfl⟩,?_,?_⟩
  · intro h
    exact (by decide : norm '_' ≠ ' ') ((window_law _ _).mp h).1
  · intro h
    exact (by decide : norm 'x' ≠ ' ') ((window_law _ _).mp h).1

end OneBlank
