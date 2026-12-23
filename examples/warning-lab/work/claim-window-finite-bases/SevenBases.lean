import SlowStep
namespace Window.Menu
open Window.Warning Window.K Window.Growing

def seven : Finset ℕ := {2,17,19,29,37,43,113}
def panelBase : ℕ := 17*19*29*37*43*113
def allowance (i : Fin 7) := 14+2*i.val
def challenge (k j : ℕ) := 2*k+4032+5544*j

set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option Elab.async false

theorem seven_valid : Panel seven := by
  refine ⟨⟨2,by decide⟩,?_⟩
  exact (by decide +kernel : ∀ m∈seven, 1<m)

theorem product_seven : product seven=2*panelBase := by decide +kernel

theorem timed : 2^504 ≡ 1 [MOD panelBase] ∧ Odd panelBase ∧ 0<panelBase := by
  decide +kernel

theorem seven_units : ∀ i : Fin 7, Nat.Coprime (slope (2*allowance i+1) (allowance i)) panelBase :=
  by decide +kernel

theorem missing67 : ∀ i : Fin 7,
    Nat.Coprime 67 (allowance i).factorial ∧
    ∀ n : Fin 67, ¬(along n.val (allowance i)).2 ≡ 2^(2*allowance i+6) [MOD 67] :=
  by decide +kernel

def at_half (i : Fin 7) : Room (allowance i) (2*allowance i+1) panelBase :=
  ⟨by omega,timed.2.2,1,slope (2*allowance i+1) (allowance i),by decide,
    (one_mul _).symm,seven_units i⟩

theorem simultaneous (i : Fin 7) (j : ℕ) :
    Copies (product seven) (allowance i) (challenge (allowance i) j) := by
  have c : 2^504 ≡ 1 [MOD (at_half i).fee] := by
    simpa only [Room.fee,at_half,one_pow,one_mul] using timed.1
  have u := (at_half i).returns (by unfold allowance;omega) timed.2.1 1
    (odd_half (allowance i)).1 c (8+11*j)
  rw [challenge,product_seven,show 2*allowance i+4032+5544*j=2*allowance i+504*(8+11*j)
      by omega]
  exact u

theorem period_link {m a b t : ℕ} (good : 2^t≡1 [MOD m]) (e : a≡b [MOD t]) :
    2^a ≡ 2^b [MOD m] := by
  have turn (w : ℕ) : 2^w ≡ 2^(w%t) [MOD m] := by
    have v := (good.pow (w/t)).mul_left (2^(w%t))
    rwa [←pow_mul,←pow_add,Nat.mod_add_div,one_pow,mul_one] at v
  have h := turn a
  rw [show a%t=b%t from e] at h
  exact h.trans (turn b).symm

theorem one_digit (i : Fin 7) (j : ℕ) :
    ¬Attainable (allowance i) 67 (challenge (allowance i) j) := by
  rintro ⟨n,h⟩
  have c : cycle (allowance i) 67=67 := ite_eq_left (missing67 i).1.gcd_eq_one
  have z : ways (n%67) (allowance i) ≡ ways n (allowance i) [MOD 67] :=
    odd_repeat (by decide) (by rw [c];exact Nat.mod_modEq n 67)
  have e : 2^(challenge (allowance i) j) ≡ 2^(2*allowance i+6) [MOD 67] :=
    period_link (t:=66) (by decide) (by rw [Nat.ModEq,challenge];omega)
  have m := (missing67 i).2 ⟨n%67,Nat.mod_lt _ (by decide)⟩
  rw [along_exact] at m
  exact m (z.trans (h.trans e))

theorem seven_forever (i : Fin 7) (j : ℕ) :
    Matches seven (allowance i) (challenge (allowance i) j) ∧
    (¬Attainable (allowance i) 67 (challenge (allowance i) j)) ∧
    ¬Realizes (allowance i) (challenge (allowance i) j) := by
  obtain ⟨f,h,_⟩ := simultaneous i j (fun _ => 0)
  refine ⟨⟨f,fun _ m => h.project (divides m)⟩,one_digit i j,?_⟩
  rintro ⟨n,_,eq⟩
  exact one_digit i j ⟨n,by rw [eq]⟩

end Window.Menu
