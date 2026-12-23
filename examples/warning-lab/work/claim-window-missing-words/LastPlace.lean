import LaterLabels
import DecodeRow
namespace Window.Missing
open Window.Roots Window.K Window.Warning Window.Address

variable {n m t w r h L b : ℕ}

theorem unroll (n m t L : ℕ) :
    seen m t (L+1) n % 2^L=seen m t L n := shorter _ (Nat.le_succ _)

theorem extra_read {n r : ℕ} (low : seen m t L n=seen m t L r)
    (diff : seen m t (L+1) n≠seen m t (L+1) r) :
    (seen m t (L+1) n).testBit L≠(seen m t (L+1) r).testBit L := by
  intro eq
  let a := seen m t (L+1) n
  let b := seen m t (L+1) r
  have e : a%2^L=b%2^L := by rw [show a%2^L=_ from unroll _ _ _ _,unroll,low]
  have hi (u : ℕ) (lt : u<2^(L+1)) : u/2^L<2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),Nat.mul_comm,←pow_succ]
    exact lt
  have ab : a.testBit L=b.testBit L := eq
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq,
    Nat.mod_eq_of_lt (hi a (below _ _)),Nat.mod_eq_of_lt (hi b (below _ _))] at ab
  have corr : a/2^L=b/2^L := by
    have u := hi a (below _ _)
    have v := hi b (below _ _)
    have p : a/2^L=1 ↔ b/2^L=1 := by simpa using congrArg (fun s => s=true) ab
    exact (show ∀ i j : ℕ, i<2 → j<2 → (i=1 ↔ j=1) → i=j by intro i j;omega) _ _ u v p
  apply diff
  have g := Nat.mod_add_div a (2^L)
  rw [e,corr,Nat.mod_add_div] at g
  exact g.symm

theorem around93 (high : 2^93 ∣ ways n 46) (base : n%512=93) : n%2^90=93%2^90 := by
  have u := lowers n (by decide : 92≤93) high
  have z := (half_exact 46).1
  have near := same46 (by decide : 11≤92) u z base
  have a := low_places (by decide : 13≤end46 92) near
  have ok := valid_iff.mp (by decide +kernel : valid 46 5 8 (93,15)=true)
  have st : Samples.Stable 46 5 8 (n%Samples.stride 5 8) 15 := by
    rw [show n%Samples.stride 5 8=93 from a]
    exact ok.2.1
  exact stay_close (by decide) st le_rfl (by decide : 15≤92) u z a

def testBit90 (x : ℕ) := (seen 23 (Scale.free 23) 91 x).testBit 90
def word9 (x : ℕ) := seen 23 (Scale.free 23) 9 x

theorem forced_bit (high : 2^93 ∣ ways n 46) (mem : word9 n=word9 93) :
    testBit90 n≠testBit90 93 := by
  have eq := (agree (by decide : 23%2=1) _ _ _).mp mem
  have slow := around93 high eq
  have h := agree (by decide : 23%2=1)
  exact extra_read ((h _ _ _).mpr slow) (mt (h _ _ _).mp (first46 high))

theorem other_power (h : Later n) : 2^93 ∣ ways n 46 :=
  lowers n (by have := new_cost;omega : 93≤Window.Slots.depth 46+3) (arrives h).2

theorem paid_bit (h : Later n) (same : word9 n=word9 93) : testBit90 n≠testBit90 93 :=
  forced_bit (other_power h) same

end Window.Missing
