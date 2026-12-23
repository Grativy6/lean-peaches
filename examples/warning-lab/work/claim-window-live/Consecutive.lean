import Inspection
namespace Window.Live
open Window.Warning Window.Warning.Lift Window.K

def segment (k w x : ℕ) (i : Fin w) := Trace k 1 x i.val

theorem segment_enough {k w : ℕ} (ge : k≤w) (x y : ℕ)
    (h : segment k w x = segment k w y) : Trace k 1 x = Trace k 1 y := by
  apply (window_iff _ _ _ _).mp
  exact fun j lt => congrFun h ⟨j,lt.trans_le ge⟩

-- Move the standard parity collision from rows 1 and 2 into the period
-- where the alarm is allowed to occur. A power of two needs a half turn.
theorem shifted {k : ℕ} (hk : 0<k) :
    ∃ u, k≤u ∧ u<2*k ∧ ∀ j, j+1<k →
      Trace k 1 (1+u) j = Trace k 1 (2+u) j := by
  have early := (last_needed k hk).1
  obtain ⟨lo,hi⟩ := stride_bounds hk
  by_cases full : stride k=2*k
  · have eq : 2^k.log2=k := by rw [stride,pow_succ'] at full;omega
    refine ⟨k,le_rfl,by omega,?_⟩
    intro j lt
    have a := early j lt
    have move (x : ℕ) : Trace k 1 (x+k) j = (Trace k 1 x j + 1)%2 := by
      have step := pulse (x+j) k k.log2 0 (by rw [eq];omega)
      rw [Nat.add_zero,eq,response,ite_eq_left le_rfl,Nat.sub_self,zero_limit] at step
      unfold Trace
      rw [Nat.add_right_comm,step]
      simp only [pow_zero,pow_one,one_mul,Nat.mod_add_mod]
    rw [move,move,a]
  · refine ⟨stride k,lo.le,by omega,?_⟩
    intro j lt
    have move (x : ℕ) : Trace k 1 (x+stride k) = Trace k 1 x :=
      (parity_phase hk _ _).mpr (Nat.add_mod_right _ _)
    rw [move,move]
    exact early j lt

theorem short_pair {k w : ℕ} (hk : 0<k) (lt : w<k) :
    ∃ x, k+1≤x ∧ x+1≤2*k+1 ∧ segment k w x = segment k w (x+1) := by
  obtain ⟨u,a,b,e⟩ := shifted hk
  refine ⟨1+u,by omega,by omega,?_⟩
  rw [show 1+u+1=2+u by omega]
  exact funext fun j => e j.val (by omega)

-- Early starts x,y share the short record. A whole-period repeat z
-- shares it as well. All three futures differ, even with unknown later hits.
theorem triple {k w : ℕ} (hk : 0<k) (lt : w<k) :
    ¬ Predict (segment k w) k (k+1) 2 := by
  obtain ⟨x,lo,hi,e⟩ := short_pair hk lt
  intro ok
  have see : FromParity (segment k w) k := fun _ _ a => funext fun i => congrFun a i.val
  have bad := essential hk see ok x lo (by omega) _ (by omega) hi e
  omega

theorem exact_window {k w : ℕ} (hk : 0<k) :
    Predict (segment k w) k (k+1) 2 ↔ k≤w ∧ Only k := by
  constructor
  · intro h
    refine ⟨le_of_not_gt fun lt => triple hk lt h,(one_private hk).mp ?_⟩
    exact transfer (fun x y he => funext fun i => congrFun he i.val) h
  · rintro ⟨ge,only⟩
    exact transfer (segment_enough ge) ((one_private hk).mpr only)

end Window.Live
