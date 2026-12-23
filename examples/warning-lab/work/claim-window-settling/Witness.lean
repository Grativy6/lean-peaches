import Countercheck
import Mathlib.Logic.Equiv.List

/- Integer lists store coefficients starting with the constant term.
   A witness includes two such lists, a sample position and a depth.
   The finite checker uses only integer and natural arithmetic. -/
namespace Window.Settling
open Polynomial Window.K Window.Warning Finset

abbrev Evidence := List ℤ × List ℤ × ℕ × ℕ

noncomputable def poly : List ℤ → ℤ[X]
  | [] => 0
  | a::l => X*poly l + C a

def pairAt (x : ℤ) : List ℤ → ℤ × ℤ
  | [] => (0,0)
  | a::l =>
    let old := pairAt x l
    (x*old.1 + a,old.1 + x*old.2)

theorem pair_exact (x : ℤ) (l : List ℤ) :
    pairAt x l = ((poly l).eval x,(poly l).derivative.eval x) := by
  induction l with
  | nil => simp [poly,pairAt]
  | cons a l ih => simp [pairAt,poly,ih,derivative_mul]

theorem list_degree (l : List ℤ) : (poly l).natDegree ≤ l.length := by
  induction l with
  | nil => simp [poly]
  | cons a l ih =>
    rw [poly,List.length_cons]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · exact natDegree_mul_le.trans (by rw [natDegree_X];omega)
    · rw [natDegree_C];omega

theorem all_lists (f : ℤ[X]) : ∃ l, poly l = f := by
  suffices ∀ d : ℕ, ∀ p : ℤ[X], p.natDegree ≤ d → ∃ l, poly l=p from this _ f le_rfl
  intro d
  induction d with
  | zero =>
    intro p h
    refine ⟨[p.coeff 0],?_⟩
    simpa [poly] using (eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)).symm
  | succ d ih =>
    intro p h
    obtain ⟨l,hl⟩ := ih p.divX (by rw [natDegree_divX_eq_natDegree_tsub_one];omega)
    exact ⟨p.coeff 0::l,by rw [poly,hl,X_mul_divX_add]⟩

def values (k y : ℕ) (u v : List ℤ) (n : ℕ) : Prop :=
  (k.factorial:ℤ) * (((along n k).2:ℤ)-y) = (pairAt n u).1^2*(pairAt n v).1

instance (k y : ℕ) (u v : List ℤ) (n : ℕ) : Decidable (values k y u v n) := by
  unfold values
  infer_instance

def Test (k y : ℕ) (w : Evidence) : Prop :=
  let u := w.1
  let v := w.2.1
  let point := pairAt (w.2.2.1:ℤ) u
  Liftable point.1 point.2 w.2.2.2 ∧
  ∀ n : Fin (k+2*u.length+v.length+1), values k y u v n.val

instance (k y : ℕ) (w : Evidence) : Decidable (Test k y w) := by
  unfold Test
  dsimp only
  infer_instance

theorem values_iff (k y : ℕ) (u v : List ℤ) (n : ℕ) :
    values k y u v n ↔ (level k y).eval (n:ℤ) = (poly u^2*poly v).eval (n:ℤ) := by
  simp only [values,along_exact,pair_exact,level,eval_sub,cleared_at,eval_C,eval_mul,eval_pow,mul_sub]

theorem test_iff (k y : ℕ) (hk : 0<k) (u v : List ℤ) (n e : ℕ) :
    Test k y (u,v,n,e) ↔ Liftable ((poly u).eval (n:ℤ)) ((poly u).derivative.eval (n:ℤ)) e ∧
      level k y = poly u^2*poly v := by
  simp only [Test,pair_exact]
  apply and_congr_right
  intro _
  constructor
  · intro samples
    let d := k+2*u.length+v.length+1
    apply eq_of_degrees_lt_of_eval_index_eq (v:=fun i : ℕ => (i:ℤ)) (range d)
    · exact Nat.cast_injective.injOn
    · rw [card_range]
      exact degree_le_natDegree.trans_lt (by
        rw [(level_degree k y hk).2]
        exact_mod_cast (show k<d by unfold d;omega))
    · rw [card_range]
      apply degree_le_natDegree.trans_lt
      exact_mod_cast (show (poly u^2*poly v).natDegree < d from
        natDegree_mul_le.trans_lt (by
          rw [natDegree_pow]
          have a := list_degree u
          have b := list_degree v
          unfold d
          omega))
    · intro i hi
      exact (values_iff _ _ _ _ _).mp (samples ⟨i,mem_range.mp hi⟩)
  · intro h i
    rw [values_iff,h]

theorem evidence_iff (k y : ℕ) (hk : 0<k) :
    (∃ w, Test k y w) ↔ ¬Fixed k (fun _ => y) := by
  rw [←countercheck _ _ hk]
  constructor
  · rintro ⟨⟨u,v,n,e⟩,ok⟩
    exact ⟨poly u,poly v,n,e,And.symm ((test_iff _ _ hk _ _ _ _).mp ok)⟩
  · rintro ⟨g,h,n,e,eq,good⟩
    obtain ⟨u,rfl⟩ := all_lists g
    obtain ⟨v,rfl⟩ := all_lists h
    exact ⟨(u,v,n,e),(test_iff _ _ hk _ _ _ _).mpr ⟨good,eq⟩⟩

end Window.Settling
