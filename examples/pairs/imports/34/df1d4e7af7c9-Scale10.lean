import Prune10
namespace Window.Digit
open Finset Seven BinarySlices.Ticket

def moved (q u k : ℕ) (w : Weights) (i : ℕ) := ((w i+k)*u)%q

theorem unit_back {q u v : ℕ} (e : (u*v)%q=1%q) (a : ℕ) :
    (a*u)%q*v ≡ a [MOD q] := by
  refine ((Nat.mod_modEq (a*u) q).mul_right v).trans ?_
  rw [Nat.mul_assoc]
  simpa only [mul_one] using (show u*v ≡ 1 [MOD q] from e).mul_left a

theorem remove_scale {q u v : ℕ} (e : (u*v)%q=1%q) (k : ℕ) (w : Weights) (i j x : ℕ) :
    (moved q u k w i+moved q u k w j+moved q u k w x)*v ≡
    w i+w j+w x+3*k [MOD q] := by
  rw [add_mul,add_mul]
  have a := ((unit_back e (w i+k)).add (unit_back e (w j+k))).add (unit_back e (w x+k))
  exact a.trans (by rw [show w i+k+(w j+k)+(w x+k)=w i+w j+w x+3*k by omega])

theorem transferred {q u v : ℕ} (e : (u*v)%q=1%q) (k : ℕ) (w : Weights)
    (h : ℕ) (i : Model) (x : ℕ) :
    (amount (moved q u k w) h i + moved q u k w x)*v ≡
    amount w h i+w x+3*k [MOD q] := by
  unfold amount
  split_ifs <;> exact remove_scale e k w _ _ x

def passes (q : ℕ) (w : Weights) (h : ℕ) := ∀ (i j : Model) (x y : ℕ),
    x<10 → y<10 → (amount w h i+w x)%q=(amount w h j+w y)%q → i=j

theorem scale_keeps {w : Weights} {q u v h : ℕ} (ok : passes q w h) (e : (u*v)%q=1%q)
    (k : ℕ) : passes q (moved q u k w) h := by
  intro i j x y lx ly same
  apply ok i j x y lx ly
  apply Nat.ModEq.add_right_cancel' (3*k)
  have g : amount (moved q u k w) h i + moved q u k w x ≡
      amount (moved q u k w) h j + moved q u k w y [MOD q] := same
  exact ((transferred e k w h i x).symm.trans (g.mul_right v)).trans (transferred e k w h j y)

def adjust (q x : ℕ) :=
  x==0 || (List.range q).any (fun u => q%((x*u)%q)==0 &&
    (List.range q).any (fun v => (u*v)%q==1%q))

set_option maxHeartbeats 1500000
theorem all_adjust : (List.range 20).all (fun q=>(List.range q).all (adjust q))=true := by
  decide +kernel

theorem normalize {q : ℕ} {w : Weights} (pos : 0<q) (lo : q<20) (ok : passes q w 2) :
    ∃ f : Weights, (∀ h,passes q w h → passes q f h) ∧ f 1=0 ∧ f 2∈pivots q ∧ ∀ i,f i<q := by
  let k := q-w 1%q
  have zero : (w 1+k)%q=0 := by
    rw [←Nat.mod_add_mod]
    unfold k
    rw [Nat.add_sub_of_le (Nat.mod_lt _ pos).le,Nat.mod_self]
  have ne : (w 2+k)%q≠0 := by
    intro h
    have z : w 1 ≡ w 2 [MOD q] :=
      Nat.ModEq.add_right_cancel' k (show w 1 + k ≡ w 2 + k [MOD q] from zero.trans h.symm)
    have bad := ok 0 1 7 8 (by decide) (by decide)
      (show (w 1+w 8+w 7)%q=(w 2+w 7+w 8)%q by
        rw [show w 2+w 7+w 8=w 2+w 8+w 7 by omega]
        exact (z.add_right _).add_right _)
    exact (by decide : (0:Model)≠1) bad
  have yes := List.all_eq_true.mp (List.all_eq_true.mp all_adjust q (List.mem_range.mpr lo))
    ((w 2+k)%q) (List.mem_range.mpr (Nat.mod_lt _ pos))
  simp only [adjust,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,Bool.and_eq_true] at yes
  obtain ⟨u,_,a,v,_,b⟩ := yes.resolve_left ne
  refine ⟨moved q u k w,fun _ p => scale_keeps p b k,?_,?_,fun _ => Nat.mod_lt _ pos⟩
  · rw [moved,←Nat.mod_mul_mod,zero,zero_mul,Nat.zero_mod]
  · exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ pos),
      beq_iff_eq.mpr (by rw [Nat.mod_mul_mod] at a;exact a)⟩

theorem normal {q : ℕ} {w : Weights} (pos : 0<q) (lo : q<20) (ok : safe q w) :
    ∃ f : Weights, safe q f ∧ f 1=0 ∧ f 2∈pivots q ∧ ∀ i,f i<q := by
  obtain ⟨f,h,c⟩ := normalize pos lo (w:=w) (ok 2 (Or.inl rfl))
  exact ⟨f,fun i p => h i (ok i p),c⟩

end Window.Digit
