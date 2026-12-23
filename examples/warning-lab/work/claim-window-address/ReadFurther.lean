import Resolution
namespace Window.Address
open Window.K Window.Warning Window.Samples

-- Probe a bounded number of continuations using the earlier two-sample
-- rule. At most 2^(e+1) choices, independent of the requested depth.
def trial (k q s e r u : ℕ) :=
  let p := (along r k).2
  let diff := (along (r+stride q s) k).2-p
  decide (2^(s+e+1) ∣ p+u*diff)

def step (k q s e r : ℕ) :=
  let u := ((List.range (2^(e+1))).find? (trial k q s e r)).getD 0
  (r+stride q s*u)%stride q (s+1)

variable {k q s e n r d : ℕ}

theorem try_iff (hi : k<2*2^q) (room : e≤s+1) (r u : ℕ) :
    trial k q s e r u=true ↔ 2^(s+e+1) ∣ ways (r+stride q s*u) k := by
  simp only [trial,decide_eq_true_eq,along_exact]
  exact (two_readings q s k r u hi).dvd_iff (Nat.pow_dvd_pow _ (by omega))

theorem some_passes (hi : k<2*2^q) (room : e≤s+1) (ok : 2^(s+e+1) ∣ ways n k) :
    ∃ u ∈ List.range (2^(e+1)), trial k q s e (n%stride q s) u=true := by
  let b := n%stride q s
  let u := (n/stride q s)%2^(e+1)
  have h : b+stride q s*u=n%2^(q+(s+e+1)) := by
    rw [show q+(s+e+1)=q+s+(e+1) by omega,pow_add]
    have x := Nat.mod_add_div (n%(stride q s*2^(e+1))) (stride q s)
    rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at x
    exact x
  refine ⟨u,List.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),(try_iff hi room _ _).mpr ?_⟩
  rw [h]
  exact (fixed_count hi (Nat.mod_mod _ _)).mpr ok

theorem step_ok (hi : k<2*2^q) (room : e≤s+1) (good : Sharp k q s e)
    (ok : 2^(s+e+1) ∣ ways n k) :
    step k q s e (n%stride q s)=n%stride q (s+1) := by
  have find := some_passes hi room ok
  unfold step
  cases eq : (List.range (2^(e+1))).find? (trial k q s e (n%stride q s)) with
  | none =>
    obtain ⟨x,mem,h⟩ := find
    exact (List.find?_eq_none.mp eq _ mem h).elim
  | some u =>
    have y := (try_iff hi room _ _).mp (List.find?_some eq)
    exact extra_bit hi room good y ok (by simp)

def dig (k q s e r : ℕ) : ℕ → ℕ
  | 0 => r
  | j+1 => step k q (s+j) e (dig k q s e r j)

theorem dig_ok (hi : k<2*2^q) (room : e≤s+1) (law : From k q s e)
    (ok : 2^d ∣ ways n k) (j : ℕ) (paid : s+j+e≤d) :
    dig k q s e (n%stride q s) j=n%stride q (s+j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [dig,ih (by omega)]
    exact step_ok hi (by omega) (law _ (by omega))
      (dvd_trans (Nat.pow_dvd_pow _ (by omega)) ok)

def combine (k q a L e d r : ℕ) :=
  let s := a+L-q
  dig k q s e r (d-(s+e))

theorem combine_ok {a L S : ℕ} (hi : k<2*2^q) (room : e≤S+1)
    (fromBase : From k q S e) (start : q+S≤a+L) (ok : 2^d ∣ ways n k) :
    combine k q a L e d (n%2^(a+L))=n%2^(depth a L q d e) := by
  let i := a+L-q
  have le : S ≤ i := by unfold i;omega
  have p : q+i=a+L := by unfold i;omega
  by_cases small : d ≤ i+e
  · have zero : d-(i+e)=0 := by omega
    have eq : depth a L q d e=a+L := by unfold depth;omega
    change dig _ _ i _ _ (d-(i+e))=_
    rw [zero,dig,eq]
  have h : From k q i e := fun _ l => fromBase _ (le.trans l)
  have got := dig_ok hi (by omega) h ok (d-(i+e)) (by omega)
  unfold stride at got
  rw [p,show q+(i+(d-(i+e)))=depth a L q d e by unfold depth;omega] at got
  exact got

end Window.Address
