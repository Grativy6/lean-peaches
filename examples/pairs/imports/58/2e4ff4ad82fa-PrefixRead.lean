import Capacity
import Std

namespace Slips

abbrev Plan := Nat → Bool
abbrev Word := Nat → Nat

def legal (n q : Nat) (s : Plan) :=
  (∀ i,s i=true → i<n) ∧ ∀ i j,s i=true → s j=true → i<j → i+q≤j
def names (s : Plan) (f : Word) := ∃ read : Nat → Nat,∀ i,s i=true → read (f i)=i
def early (n q : Nat) (f : Word) := ∀ s,legal n q s → names s f
def complete (n : Nat) (f g : Word) := ∃ read : Nat → Nat → Nat,
  ∀ i,i<n → read (f i) (g i)=i
def small (n p : Nat) (f : Word) := ∀ i,i<n → f i<p
def works (n q p r : Nat) (f g : Word) :=
  small n p f ∧ small n r g ∧ early n q f ∧ complete n f g
def possible (n q p r : Nat) := ∃ f g,works n q p r f g
def narrow (n q : Nat) (f : Word) :=
  ∀ i j,i<n → j<n → i<j → f i=f j → j<i+q

variable {n q p r w i j : Nat} {f g : Word} {s : Plan}

theorem read_out (R : names s f) (I : s i=true) (J : s j=true) (E : f i=f j) : i=j := by
  obtain ⟨a,A⟩ := R
  exact (A i I).symm.trans ((congrArg a E).trans (A j J))

theorem lookup (L : ∀ i,s i=true → i<n)
    (H : ∀ i j,s i=true → s j=true → f i=f j → i=j) : names s f := by
  refine ⟨fun a => ((List.range n).find? (fun i => s i && (f i==a))).getD 0,?_⟩
  intro i I
  dsimp only
  cases E : (List.range n).find? (fun j => s j && (f j==f i)) with
  | some j =>
    have A := List.find?_some E
    simp only [Bool.and_eq_true,beq_iff_eq] at A
    exact H j i A.1 I A.2
  | none =>
    have F := List.find?_eq_none.mp E _ (List.mem_range.mpr (L i I))
    simp [I] at F

theorem early_iff (n q : Nat) (f : Word) : early n q f ↔ narrow n q f := by
  constructor
  · intro H i j I J L E
    apply Decidable.byContradiction
    intro N
    let s : Plan := fun k => decide (k=i ∨ k=j)
    have P : legal n q s := by
      unfold legal s
      simp only [decide_eq_true_eq]
      constructor <;> intros <;> omega
    exact (Nat.ne_of_lt L (read_out (H s P) (by simp [s]) (by simp [s]) E)).elim
  · intro H s P
    apply lookup P.1
    intro i j I J E
    have x := P.1 i I
    have y := P.1 j J
    rcases Nat.lt_trichotomy i j with l|l|l
    · have := P.2 i j I J l
      have := H i j x y l E
      omega
    · exact l
    · have := P.2 j i J I l
      have := H j i y x l E.symm
      omega

theorem complete_iff (n : Nat) (f g : Word) : complete n f g ↔
    ∀ i j,i<n → j<n → f i=f j → g i=g j → i=j := by
  constructor
  · rintro ⟨read,A⟩ i j I J E H
    exact (A i I).symm.trans ((by rw [E,H] : read (f i) (g i)=read (f j) (g j)).trans (A j J))
  · intro H
    refine ⟨fun a b => ((List.range n).find? (fun i => (f i==a) && (g i==b))).getD 0,?_⟩
    intro i I
    dsimp only
    cases E : (List.range n).find? (fun j => (f j==f i) && (g j==g i)) with
    | some j =>
      have A := List.find?_some E
      simp only [Bool.and_eq_true,beq_iff_eq] at A
      exact H j i (List.mem_range.mp (List.mem_of_find?_eq_some E)) I A.1 A.2
    | none =>
      have F := List.find?_eq_none.mp E _ (List.mem_range.mpr I)
      simp at F

theorem fit (P : small n p f)
    (H : ∀ i j,i<n → j<n → f i=f j → i=j) : n≤p := by
  apply WispCapacity.capacity (fun i : Fin n => (⟨f i,P _ i.isLt⟩ : Fin p))
  exact fun i j E => Fin.ext (H i j i.isLt j.isLt (congrArg Fin.val E))

def pack (r : Nat) (f g : Word) (i : Nat) := f i*r+g i

theorem room (P : small n p f) (R : small n r g) (H : complete n f g) : n≤p*r := by
  apply fit (f:=pack r f g)
  · intro i I
    have A := Nat.mul_le_mul_right r (P i I)
    rw [Nat.succ_mul] at A
    have := R i I
    unfold pack;omega
  · intro i j I J E
    unfold pack at E
    have A := R i I
    have B := R j J
    have Y : f i=f j := by
      rcases Nat.lt_trichotomy (f i) (f j) with x|x|x
      · have U := Nat.mul_le_mul_right r x
        rw [Nat.succ_mul] at U
        omega
      · exact x
      · have U := Nat.mul_le_mul_right r x
        rw [Nat.succ_mul] at U
        omega
    rw [Y] at E
    exact (complete_iff n f g).mp H i j I J Y (by omega)

theorem far (L : i<j) (M : i%q=j%q) : i+q≤j := by
  have A := Nat.mod_add_div i q
  have B := Nat.mod_add_div j q
  have E : i/q<j/q := Nat.lt_of_mul_lt_mul_left (show q*(i/q)<q*(j/q) by omega)
  have Z := Nat.mul_le_mul_left q E
  rw [Nat.mul_succ] at Z
  omega

theorem coarse (Q : 0<q) (P : small n p f) (A : early n q f) : n≤p*q := by
  have L := (early_iff _ _ _).mp A
  apply room P (g:=fun i => i%q) (fun i _ => Nat.mod_lt _ Q)
  apply (complete_iff _ _ _).mpr
  intro i j I J E M
  rcases Nat.lt_trichotomy i j with x|x|x
  · exact False.elim ((Nat.not_le_of_lt (L i j I J x E)) (far x M))
  · exact x
  · exact False.elim ((Nat.not_le_of_lt (L j i J I x E.symm)) (far x M.symm))

def head (w i : Nat) := i/w
def tail (w i : Nat) := i%w

theorem divide (W : 0<w) (Q : w≤q) (R : w≤r) (P : n≤p*w) :
    works n q p r (head w) (tail w) := by
  refine ⟨fun i I => (Nat.div_lt_iff_lt_mul W).mpr (Nat.lt_of_lt_of_le I P),
    fun i _ => Nat.lt_of_lt_of_le (Nat.mod_lt _ W) R,?_,?_⟩
  · apply (early_iff _ _ _).mpr
    intro i j _ _ _ E
    unfold head at E
    have A := Nat.mod_add_div i w
    have B := Nat.mod_add_div j w
    rw [E] at A
    have := Nat.mod_lt j W
    omega
  · exact ⟨fun a b => b + w*a,fun i _ => Nat.mod_add_div i w⟩

theorem together (n q p r : Nat) (Q : 0<q) :
    possible n q p r ↔ n≤p*q ∧ n≤p*r := by
  constructor
  · rintro ⟨f,g,F,G,A,B⟩
    exact ⟨coarse Q F A,room F G B⟩
  rintro ⟨A,B⟩
  by_cases Z : n=0
  · subst n
    exact ⟨fun _ => 0,fun _ => 0,fun _ I => by omega,fun _ I => by omega,
      (early_iff _ _ _).mpr (by unfold narrow;intros;omega),⟨fun _ _ => 0,by intros; omega⟩⟩
  have T : 0<r := by
    cases r
    · simp at B;contradiction
    · omega
  have L : n≤p*min q r := by
    rcases Nat.le_total q r with H|H
    · rwa [Nat.min_eq_left H]
    · rwa [Nat.min_eq_right H]
  exact ⟨_,_,divide (w:=min q r) (by omega) (by omega) (by omega) L⟩

end Slips
