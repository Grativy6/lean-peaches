import TailRoots
import JetProof
import TreeData

noncomputable section
namespace Stripes.Tree
open Polynomial Window.Settling

/-- Residues from later interpolation indices. For a linear leaf
    reserve the certified extra root address as well. -/
def Wanted (k a d c code x y : ℕ) : Prop :=
  (y%2^d = a ∧ c<y ∧ y≤k) ∨ (code ≠ 0 ∧ y=x)

theorem old_word {k a d c x v h : ℕ} (rem : x % 2^d = a)
    (test : (2:ℤ)^(v+h) ∣ (low k x 0 c).a) :
    (2:ℤ)^(v+h) ∣ (onDisk a d (segment k c)).eval ((x/2^d:ℕ):ℤ) := by
  rw [link,first,constant] at test
  have sum : (a:ℤ) + 2^d*((x/2^d:ℕ):ℤ) = (x:ℤ) := by
    exact_mod_cast (show a+2^d*(x/2^d)=x by rw [← rem,Nat.mod_add_div])
  rw [onDisk,eval_comp,eval_add,eval_mul,eval_C,eval_C,eval_X,sum]
  exact test

theorem accepted {k a d c v code H x y : ℕ}
    (test : accept k a d c v code H x) (request : Wanted k a d c code x y) :
    y < 2^H ∧ y%2^d=a ∧ degree2 (onDisk y H (segment k k)) = 1 := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at test
  obtain ⟨⟨⟨⟨pos,min,lo,wide,le,_,_⟩,price⟩,pass⟩,claim⟩ := test
  have q := jet_layer pass pos min
  unfold Wanted at request
  by_cases z : code=0
  · rw [ite_eq_left z] at q price
    obtain ⟨fit,large,inK⟩ := request.resolve_right (fun h => h.1 z)
    have high := inK.trans_lt wide
    refine ⟨high,fit,?_⟩
    have g := Lift.under_zero q (y/2^d) (H-d)
    rw [descendant _ lo fit] at g
    rw [final_degree high wide (descend_ready lo fit g (by omega)) le,g.degree,
      ite_eq_left (And.intro large inK)]
  · obtain ⟨⟨limit,rem,free⟩,witness⟩ := claim.resolve_left z
    rw [ite_eq_right z] at q price
    have bound : y < 2^H := by omega
    have fit : y%2^d=a := request.elim (fun h => h.1) (fun h => h.2.symm ▸ rem)
    refine ⟨bound,fit,?_⟩
    obtain ⟨u,hu,g⟩ := linear_refine q (short_word lo limit) (old_word rem witness)
      (short_word lo bound)
    rw [descendant _ lo fit] at g
    rw [final_degree bound wide (descend_ready lo fit g (by omega)) le,g.degree]
    have iff : y / 2^d = x / 2^d ↔ y=x := by
      constructor
      · intro eq
        have ey := Nat.mod_add_div y (2^d)
        have ex := Nat.mod_add_div x (2^d)
        rw [fit,eq] at ey
        rw [rem] at ex
        exact ey.symm.trans ex
      · rintro rfl; rfl
    simp only [iff]
    split_ifs <;> omega

end Stripes.Tree
