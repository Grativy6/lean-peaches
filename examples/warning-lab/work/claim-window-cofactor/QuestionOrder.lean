import FourDoors
noncomputable section
namespace Window.Cofactor
open Window.K Window.Warning Window.Inside Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}

open Window.Warning.Lift

def location (i : Fin 4) := seed33 (door i)
/-- Bit positions in the formal statements start at 0. -/
def digit (n j : ℕ) := n / 2^j % 2
def adaptive (n : ℕ) := (digit n 0, digit n (if digit n 0=1 then 1 else 3))
def rigid (n i j : ℕ) := (digit n i,digit n j)
def works (i j : ℕ) := ∀ x y : Fin 4,
    rigid (location x) i j = rigid (location y) i j → x=y
instance (i j : ℕ) : Decidable (works i j) := by unfold works;infer_instance

def withThree (n : ℕ) := (digit n 0,digit n 1,digit n 3)

theorem three_fixed : ∀ x y : Fin 4, withThree (location x)=withThree (location y) → x=y :=
  by decide +kernel

theorem two_steps : ∀ x y : Fin 4, adaptive (location x)=adaptive (location y) → x=y :=
  by decide +kernel

theorem no_early : ∀ i j : Fin 11, i.val≤j.val →
    (works i.val j.val ↔ i.val=0 ∧ j.val=10) := by decide +kernel

theorem tied : location 1 % 8=location 3 % 8 ∧ location 1%16 ≠ location 3%16 := by
  decide +kernel

theorem price : ∀ h : Fin 4 → Fin 3, ∃ x y : Fin 4, x≠y ∧ h x=h y := by
  intro h
  by_contra! miss
  have inj : Function.Injective h := fun x y eq => by
    by_contra ne
    exact miss x y ne eq
  have := Fintype.card_le_of_injective h inj
  simp at this

theorem copy_digit (h : continuation n) (low : i < 37) :
    digit n i=digit (location (pick n)) i := by
  have same := (Window.Cofactor.branch h).of_dvd (Nat.pow_dvd_pow 2 low)
  unfold Nat.ModEq at same
  rw [pow_succ] at same
  rw [digit,digit,←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self (location ..),same]
  rfl

theorem copy_steps (h : continuation n) : adaptive n=adaptive (location (pick n)) := by
  have u := copy_digit h (by decide : 0<37)
  rw [adaptive,adaptive,u]
  exact congrArg (fun v => (_,v)) (copy_digit h (by split <;> decide))

theorem changing (u : continuation n) (v : continuation y) :
    adaptive n=adaptive y ↔ n=y := by
  constructor
  · rw [copy_steps u,copy_steps v]
    exact fun e => collision u v (two_steps _ _ e)
  exact fun e => congrArg adaptive e

theorem earliest (u : continuation n) (v : continuation y) :
    rigid n 0 10=rigid y 0 10 ↔ n=y := by
  constructor
  · have usePair : works 0 10 := (no_early 0 10 (by decide)).mpr ⟨rfl,rfl⟩
    rw [rigid,rigid,copy_digit u (by decide : 0<37),copy_digit u (by decide : 10<37),
      copy_digit v (by decide : 0<37),copy_digit v (by decide : 10<37)]
    exact fun e => collision u v (usePair _ _ e)
  rintro rfl; rfl

def fiveWords (i : Fin 5) : ℕ :=
  if h : i.val<4 then location ⟨i.val,h⟩ else 33
def fixedThree (n : ℕ) := (digit n 0,digit n 10,digit n 36)

theorem extra_depth : fiveWords 0%2^36=fiveWords 4%2^36 ∧
    fiveWords 0%2^37≠fiveWords 4%2^37 := by decide +kernel

theorem all_three : ∀ x y : Fin 5, fixedThree (fiveWords x)=fixedThree (fiveWords y) → x=y :=
  by decide +kernel

theorem record (h : n∈allRows) : fixedThree n=fixedThree (fiveWords (label5 n)) := by
  rcases h with rfl|late
  · decide +kernel
  have eq : fiveWords (label5 n)=location (pick n) := by
    rw [label5,ite_eq_right (ticket late).2.1,fiveWords,dite_eq_left (show (pick n).castSucc.val<4 from (pick n).isLt)];rfl
  rw [eq,fixedThree,fixedThree,copy_digit late (by decide : 0<37),
      copy_digit late (by decide : 10<37),copy_digit late (by decide : 36<37)]

theorem identifies_all (x : n∈allRows) (y' : y∈allRows) :
    fixedThree n=fixedThree y ↔ n=y := by
  constructor
  · rw [record x,record y']
    exact fun e => inject x y' (all_three _ _ e)
  rintro rfl; rfl

end Window.Cofactor
