import Loss

/- The obstruction is sharp for each past and for each number of dates.
   The earliest pair is unique up to exchanging its members. -/
namespace Futures
open GapWord Loss

theorem length (b : ℕ) (d : Bool) : (swap b d).length=b+2 := by simp [swap]

theorem distinct (b : ℕ) : swap b true ≠ swap b false := by simp [swap]

theorem agree (p : Word) (b : ℕ) :
    agrees b (swap b true ++ p) (swap b false ++ p) := by
  induction b with
  | zero => simp [agrees,swap,changes]
  | succ b ih =>
    have a := ih.1
    have c := ih.2
    have l : (swap b true).length = (swap b false).length := by rw [length,length]
    rw [agrees,show swap (b+1) true = true :: swap b true by simp [swap,List.replicate_succ],
      show swap (b+1) false = true :: swap b false by simp [swap,List.replicate_succ]]
    simp only [List.cons_append,changes,a,dates,List.take_succ_cons,List.length_append,l,c]
    exact ⟨trivial,trivial⟩

theorem end_gap (p : Word) (b : ℕ) (e : Bool) :
    last (swap (b+1) e ++ p) = p.length + b + 3 := by
  rw [show swap (b+1) e = true :: swap b e by simp [swap,List.replicate_succ]]
  simp only [List.cons_append,last,List.length_append,length]
  omega

theorem count (p : Word) (b : ℕ) (e : Bool) :
    changes (swap b e ++ p) = changes p + b + 1 := by
  induction b with
  | zero => cases e <;> simp [swap,changes]
  | succ b ih =>
    rw [show swap (b+1) e = true :: swap b e by simp [swap,List.replicate_succ]]
    rw [List.cons_append,changes,ih]
    omega

def canHide (p : Word) (b k : ℕ) :=
  ∃ u v : Word, u.length=k ∧ v.length=k ∧ u ≠ v ∧ agrees b (u++p) (v++p)

theorem first (p : Word) (b : ℕ) : IsLeast {k : ℕ | canHide p b k} (b+2) := by
  refine ⟨⟨_,_,length b true,length b false,distinct b,agree p b⟩,?_⟩
  rintro k ⟨u,v,l,m,d,h⟩
  exact (forced (l.trans m.symm) d h).1.trans_eq l

/-- An equivalent description of the two clocks at the first collision. -/
theorem reading (p : Word) (e : Bool) :
    clocks (swap 1 e ++ p) = (p.length+3,changes p+2) := by
  rw [clocks,end_gap p 0,count]

end Futures
