import Ambiguity

/- Can a single encoder attain the sharp price for every change
   count without first reading it? The original binary comparison
   already gives priority to the longest quiet stretch. -/
namespace EarliestView
open RingJob Selection QuietArc Slice Origin
open scoped Fin.NatCast
variable {h f m d : ℕ} [NeZero h] {w u v : Word h}

theorem smaller_prefix (q : Selection.code u h ≤ Selection.code v h)
    {n} (l : n≤h) : Selection.code u n ≤ Selection.code v n := by
  suffices ∀ t, Selection.code u t ≤ Selection.code v t → n≤t → Selection.code u n≤Selection.code v n from this h q l
  intro t
  induction t with
  | zero => intro r g; rwa [show n=0 by omega]
  | succ t ih =>
    intro r g
    by_cases e : n=t+1
    · rwa [e]
    rw [Selection.code,Selection.code] at r
    exact ih (by split at r <;> split at r <;> omega) (by omega)

theorem quiet_prefix (a : u 0=true) (b : v 0=true) (q : Selection.code u h ≤ Selection.code v h)
    (l : d<h) (clear : ∀ k : ℕ, 1≤k → k≤d → v (k:Fin h)=false) :
    Selection.code u (d+1)=Selection.code v (d+1) := by
  induction d with
  | zero => simp [Selection.code,a,b]
  | succ d ih =>
    have z := ih (by omega) (fun k p m => clear k p (by omega))
    have t := smaller_prefix q (n:=d+1+1) (by omega)
    have next : ∀ w : Word h, Selection.code w (d+1+1) =
        2*Selection.code w (d+1)+(if w ((d+1:ℕ):Fin h) then 1 else 0) := fun _ => rfl
    rw [next u,next v,z,clear (d+1) (by omega) le_rfl] at t ⊢
    cases e : u ((d+1:ℕ):Fin h) with
    | false => rfl
    | true => rw [e] at t;simp at t;omega

theorem quiet_iff {i : Fin h} (p : 1≤m) (s : m<h) :
    candidate w m i ↔ w i=true ∧
      ∀ k : ℕ, 1≤k → k≤h-m → move w i (k:Fin h)=false := by
  constructor
  · rintro ⟨a,b⟩
    refine ⟨a,?_⟩
    intro k l u
    cases e : move w i (k:Fin h) with
    | false => rfl
    | true =>
      have v := b _ e
      have eq : (k:Fin h).val=k := by rw [Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
      have ne : (k:Fin h)≠0 := by
        intro z
        rw [z,Fin.val_zero] at eq
        omega
      rw [show i-(i+(k:Fin h)) = -(k:Fin h) by simp,Fin.val_neg,ite_eq_right ne,eq] at v
      omega
  rintro ⟨a,b⟩
  refine ⟨a,?_⟩
  intro j e
  by_cases eq : j=i
  · rwa [eq,sub_self,Fin.val_zero]
  by_contra! g
  have z : j-i ≠ 0 := sub_ne_zero.mpr eq
  have l : 1≤(j-i).val := by
    have t : (j-i).val ≠ 0 := fun v => z (Fin.ext v)
    omega
  rw [← neg_sub j i,Fin.val_neg,ite_eq_right z] at g
  have t := b _ l (by omega)
  rw [Fin.natCast_eq_mk (j-i).isLt] at t
  simp [move,e] at t

theorem preferred {i j : Fin h} (a : best w i)
    (p : 1≤m) (s : m<h) (n : 2≤h) (b : candidate w m j) :
    candidate w m i := by
  obtain ⟨u,v⟩ := (quiet_iff p s).mp b
  have l : h-m<h := by omega
  have e : Selection.code (move w i) (h-m+1) = Selection.code (move w j) (h-m+1) :=
    quiet_prefix (by simpa [move] using a.1.1) (by simpa [move]) (a.2 j (valid b s n)) l v
  apply (quiet_iff p s).mpr
  exact ⟨a.1.1,fun k m g => (same_bits e k (by omega)).trans (v k m g)⟩

theorem affordable (r : domain f w) (p : 0<f) (s : f<h) :
    (pick w).val < cost h f := by
  obtain ⟨i,b⟩ := finds r p s
  obtain ⟨l,u,_⟩ := arithmetic p s
  have v := preferred (picked r.1) l u (by omega) b
  simpa using v.2 _ r.1.1

end EarliestView
