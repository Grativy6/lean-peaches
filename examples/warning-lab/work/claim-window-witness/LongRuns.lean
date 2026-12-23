import FirstFailure

namespace Window.Witness
open Window.Samples Window.K Window.Warning Window.Block Finset

/-- One leading bit followed by at least 9u+3 zero bits. Offsets start
    at zero from the low end. A finite prefix must cover the whole test. -/
def Spotted (i j u : ℕ) :=
  5≤u ∧ (alert (climb 4 i j) (4+precision j) (9*u+3)).testBit u=true

def candidate (i j u : ℕ) := climb 4 i j % 2^(u+1)

theorem spotted_iff {i j u : ℕ} (idx : i<16) :
    Spotted i j u ↔ 5≤u ∧ 10*u≤precision j ∧
      ∃ n, n%16=i ∧ n.log2=u ∧ strong n := by
  constructor
  · intro h
    obtain ⟨ge,flag⟩ := h
    have a := (alert_iff _ _ _ _).mp flag
    have c := a.1
    have le : 10*u≤precision j := by omega
    let n := candidate i j u
    have small : n<2^(u+1) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have bit : n.testBit u=true := by
      rw [show n=candidate i j u from rfl,candidate,Nat.testBit_mod_two_pow,
          decide_eq_true (by omega : u<u+1),a.2.1]
      rfl
    have large : 2^u≤n :=
      le_of_not_gt fun lo => by rw [Nat.testBit_lt_two_pow lo] at bit;contradiction
    have paid := (Nat.pow_le_pow_right (by decide : 0<2) ge).trans large
    have nz : n≠0 := by omega
    have size : n.log2=u := by
      have lo := (Nat.le_log2 nz).mpr large
      have hi := (Nat.log2_lt nz).mpr small
      omega
    have same : n%16=i := by
      have q := (climb_ok 4 i j idx).1
      unfold n candidate
      rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : 4≤u+1))]
      exact q
    refine ⟨ge,le,n,same,size,by omega,?_⟩
    unfold Plenty
    rw [size]
    apply (run_iff (m:=4) (j:=j) (L:=9*u+3) nz le (by omega)).mpr
    change (alert (climb 4 (n%16) j) (4+precision j) (9*u+3)).testBit n.log2=true ∧
      candidate (n%16) j n.log2=n
    rw [same,size]
    exact ⟨flag,rfl⟩
  · rintro ⟨ge,le,n,same,rfl,h⟩
    have := h.1
    have p := (run_iff (m:=4) (j:=j) (L:=9*n.log2+3) (by omega : n≠0) le (by omega)).mp h.2
    exact ⟨ge,by rw [←same];exact p.1⟩

theorem same_marker {i j u v h : ℕ} (idx : i<16) (x : Spotted i j u) (y : Spotted i h v) :
    u=v := by
  obtain ⟨_,_,p,pi,pu,ph⟩ := (spotted_iff idx).mp x
  obtain ⟨_,_,q,qi,qv,qh⟩ := (spotted_iff idx).mp y
  exact pu.symm.trans ((congrArg Nat.log2 (lone ph qh (pi.trans qi.symm))).trans qv)

theorem persistent {i j u h : ℕ} (idx : i<16) (x : Spotted i j u) (le : j≤h) :
    Spotted i h u := by
  rw [spotted_iff idx] at x ⊢
  obtain ⟨lo,paid,q⟩ := x
  refine ⟨lo,?_,q⟩
  exact paid.trans (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0<2)
    (Nat.add_le_add_right le 1)) 2)

theorem all_extra_spotted {n : ℕ} (h : Extra n 16) (other : n≠33) :
    ∃ j, Spotted (n%16) j n.log2 := by
  have s := every_extra h other
  have l := late s
  have big (j : ℕ) : j ≤ precision j := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => rw [precision_next];omega
  exact ⟨10*n.log2,(spotted_iff (Nat.mod_lt _ (by decide : 0<16))).mpr
    ⟨by omega,big _,n,rfl,rfl,s⟩⟩

end Window.Witness
