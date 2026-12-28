import Stairs
namespace Twenty
open Window.Address Window.K Window.Warning

abbrev Panel := List Nat
def bit (x i : Nat) := (seen 10 27 (i+1) x).testBit i
def equal (l : Panel) (x y : Nat) := ∀ i∈l, bit x i=bit y i
def target (d : Nat) := max 8 (d-1)
def pass (d n : Nat) := 2^d ∣ ways n 20
def good (d N : Nat) (l : Panel) := ∀ x y, N≤x → N≤y → pass d x → pass d y →
  equal l x y → x%2^target d=y%2^target d
def sufficient (d N b : Nat) := ∃ l : Panel,l.length≤b ∧ good d N l
def first : Panel := List.range 7
def middle : Panel := [1,2,3,4,5,6]
def five : Panel := [0,9,11,13,14]

/- Pin the same low-first coefficient list as the signed Rocq reading.
   This also keeps arithmetic tests independent of the cost of computing
   the square fit again at every sampled row. -/
def fit : List Int := [-418087965763436544000,18225456418431959040,1247567136320126976,
  48618138752778240,1509473208238080,40193344143360,1066714267648,
  28689039360,99614720,0,1048576]

theorem tape : Window.Turn.reversed 10 (Window.EvenRoot.coeffRoot 10)=fit := by
  decide +kernel

def short (L x : Nat) :=
  takeBits L (slice 27 (Window.Turn.value (Window.Turn.shift 20 x) fit))

theorem actual (L x : Nat) : short L x=seen 10 27 L x := by
  rw [short,←tape,Window.Turn.reversed_value]
  rfl

theorem digit {i L : Nat} (x : Nat) (I : i<L) :
    bit x i = (seen 10 27 L x).testBit i := by
  have H : seen 10 27 L x % 2^(i+1) = seen 10 27 (i+1) x := shorter _ I
  rw [bit,←H,Nat.testBit_mod_two_pow,decide_eq_true (by omega : i < i+1)]
  rfl

def rung (s : Nat) := 6+s
def reach (d : Nat) := 4+d
def allowed (d x : Nat) := decide ((along x 20).2%2^d=0)
theorem checked (d x : Nat) : allowed d x=true ↔ pass d x := by
  rw [allowed,along_exact,decide_eq_true_eq,pass,Nat.dvd_iff_mod_eq_zero]

def rows : Nat → List Nat
  | 0 => (List.range 1024).filter (allowed 6)
  | u+1 =>
    let xs := rows u
    (xs++xs.map (fun x => x+2^reach (rung u))).filter (allowed (rung (u+1)))

theorem lift_step (x k : Nat) :
    x%2^(k+1) = x%2^k ∨ x%2^(k+1) = x%2^k+2^k := by
  have A := Nat.mod_lt x (Nat.two_pow_pos (k+1))
  have B := Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 (Nat.le_succ k))
  rw [Nat.pow_succ] at A B ⊢
  have C := Nat.mod_add_div (x%(2^k*2)) (2^k)
  have U : (x%(2^k*2))/2^k<2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr
    (by rw [Nat.mul_comm 2 (2^k)];exact A)
  rw [B] at C
  have small (a : Nat) (b : a<2) : a=0 ∨ a=1 := by omega
  rcases small _ U with h|h <;>
    rw [h] at C <;> simp at C <;> omega

theorem hits {x} (u : Nat) (P : pass (rung u) x) : x%2^reach (rung u) ∈ rows u := by
  have H : allowed (rung u) (x%2^reach (rung u))=true :=
    (checked _ _).mpr ((fixed_count (q:=4) (by decide : 20<2*2^4) (Nat.mod_mod x _)).mpr P)
  induction u with
  | zero =>
    rw [rows,List.mem_filter]
    exact ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)),H⟩
  | succ u ih =>
    rw [rows,List.mem_filter]
    refine ⟨?_,H⟩
    have A : pass (rung u) x :=
      dvd_trans (Nat.pow_dvd_pow 2 (show rung u≤rung (u+1) by unfold rung;omega)) P
    have B := ih A ((checked _ _).mpr ((fixed_count (q:=4) (by decide : 20<2*2^4)
      (Nat.mod_mod x _)).mpr A))
    rcases lift_step x (reach (rung u)) with K|K
    · exact List.mem_append.mpr (Or.inl (K.symm ▸ B))
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,B,K.symm⟩))

def readAt (l : Panel) (L n : Nat) := l.map (short L n).testBit
def table (l : Panel) (u : Nat) := (rows u).map (fun n => (readAt l (9+u) n,n%256))
def valid (xs : List (List Bool × Nat)) :=
  xs.all fun a => xs.all (fun b => !(a.1==b.1) || (a.2==b.2))
def tested (l : Panel) (u : Nat) :=
  l.all (fun i => decide (i<9+u)) && valid (table l u)

theorem reduce {d a n} (D : a≤d) (P : pass d n) : pass a n :=
  dvd_trans (Nat.pow_dvd_pow 2 D) P

theorem table_entry {l : Panel} {d u x} (D : rung u≤d) (P : pass d x)
    (T : ∀ i∈l,i<9+u) : (l.map (bit x),x%256)∈table l u := by
  let n := x%2^reach (rung u)
  have E : n%2^reach (rung u)=x%2^reach (rung u) := Nat.mod_mod _ _
  have U : n%256=x%256 := clip E (show 8≤reach (rung u) by unfold rung reach;omega)
  have V : seen 10 27 (9+u) n=seen 10 27 (9+u) x :=
    digit_address resolves20 (clip E (show 1+(9+u)≤reach (rung u) by unfold rung reach;omega))
  refine List.mem_map.mpr ⟨n,hits u (reduce D P),Prod.ext ?_ U⟩
  change readAt l (9+u) n=l.map (bit x)
  apply List.map_congr_left
  intro i I
  rw [actual,V,digit x (T i I)]

theorem restores {l : Panel} {u} (M : tested l u=true)
    {d x y} (D : rung u≤d) (X : pass d x) (Y : pass d y) (E : equal l x y) : x%256=y%256 := by
  simp only [tested,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at M
  have A := table_entry D X M.1
  have B := table_entry D Y M.1
  have H := List.all_eq_true.mp (List.all_eq_true.mp M.2 _ A) _ B
  have G : l.map (bit x) = l.map (bit y) := List.map_congr_left E
  simpa [G] using H

theorem ready {l u} (M : tested l u=true) (d N : Nat) (D : rung u≤d) : good d N l := by
  intro x y I J X Y E
  have K := restores M D X Y E
  have K' := digit_address (i:=7) resolves20 (n:=x) (r:=y) K
  have S : Decides 10 27 d 7 (target d) N := (stairs20 (d:=d)
    (by unfold rung at D;omega) _ _ _).mpr (by simp [target,cap20])
  exact S _ _ I J X Y K'

end Twenty
