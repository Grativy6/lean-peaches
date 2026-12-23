import LaneWalk
import RootDensity

noncomputable section
namespace Stripes.Lanes
open Polynomial Window.Roots

variable {k a d c v code H x i B h : ℕ}

theorem target_slot (room : 2^v<B) (code i : ℕ) :
    slot B (2^v*((if code=1 then 0 else 1)+(if code=0 then 0 else B))) i =
    if i=0 ∧ code≠1 ∨ i=1 ∧ code≠0 then 2^v else 0 := by
  have positive := Nat.two_pow_pos v
  have h : (if code=1 then 0 else 2^v)<B := by split <;> omega
  have j : (if code=0 then 0 else 2^v)<B := by split <;> omega
  have step : 2^v*((if code=1 then 0 else 1)+(if code=0 then 0 else B)) =
      (if code=1 then 0 else 2^v)+B*(if code=0 then 0 else 2^v) := by
    split_ifs <;> ring
  rw [step,two_slots h j]
  split_ifs <;> omega

theorem fast_correct (price : d ≤ v) (bound : c<a+2^d) (ok : fast k a d c v code) :
    Tree.checkJet k a d c v code := by
  have high : d<v+1 := by omega
  have room := Nat.pow_lt_pow_right (by decide : 1<2) high
  have step := (walk_ok (v:=v+1) rfl high (by omega : c<a+2^(v+1)) k (v/d+1)).1
  simp only [fast,beq_iff_eq] at ok
  simp only [Tree.checkJet,Tree.matchesCode,List.all_eq_true,List.mem_range,beq_iff_eq]
  intro i le
  rw [(Tree.jet_correct k a d (v/d) c).1 _ (by omega)]
  have check := (step.reads i le).symm.eq
  rw [ok,target_slot (Nat.pow_lt_pow_right (by decide) (by omega)),Nat.cast_pow,
    Nat.cast_ofNat] at check
  dsimp
  rw [check]
  have pos := pow_pos (by decide : (0:ℤ)<2) v
  split
  · push_cast
    rw [Int.emod_eq_of_lt pos.le (by rw [pow_succ];omega)]
  simp

theorem accepted (ok : check k a d c v code H x) :
    Tree.accept k a d c v code H x := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨terms,price⟩,fastOK⟩,word⟩ := ok
  obtain ⟨pos,min,low,high,inside,addr,top⟩ := terms
  simp only [Tree.accept,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq]
  refine ⟨⟨⟨⟨pos,min,low,high,inside,addr,top⟩,?_⟩,fast_correct min top fastOK⟩,?_⟩
  · apply Bundle.total_price (q:=0) (k:=k) addr top
    simpa using price
  simpa only [Bundle.eval_word] using word

theorem tree_sound {s : Tree.Cover} (ok : valid k a d s) : Tree.valid k a d s := by
  induction s generalizing a d with
  | leaf => exact accepted ok
  | fork l r ih jh =>
    rw [valid,Bool.and_eq_true] at ok
    exact Tree.join (ih ok.1) (jh ok.2)

theorem lower {s : Tree.Cover} (ok : total k h s) : k ≤ (places k).card+h := by
  simp only [total,Bool.and_eq_true,decide_eq_true_eq] at ok
  have bound := Tree.certificate_lower (tree_sound ok.1)
  omega

theorem full {s : Tree.Cover} (ok : total k 0 s) : (places k).card=k :=
  (Density.root_cap _).antisymm (by simpa using lower ok)

theorem full_range {xs : List Tree.Cover} (ok : verify k xs) :
    ∀ i<xs.length, (places (k+i)).card=k+i := by
  induction xs generalizing k with
  | nil => simp
  | cons t rest ih =>
    rw [verify,Bool.and_eq_true] at ok
    rw [List.length_cons]
    intro j le
    cases j with
    | zero => exact full ok.1
    | succ i =>
      rw [show k+i.succ=k+1+i by omega]
      exact ih ok.2 i (by omega)

end Stripes.Lanes
