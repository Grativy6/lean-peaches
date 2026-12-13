import FourthCardProof
import CollatzMarks.Fourth.Records

/-! Translate the two tree counts to statements about the actual printed
card. q runs over the twelve trits of (n-5)/12, in one-to-one correspondence
with checkpoint readings modulo 3^13. -/
namespace FourthChanges
open CollatzMarks Across Fourth MovingCut FourthCardProof Finset

def r (q : ℕ) := (5+12*q)%1594323

theorem distinct {q j : ℕ} (a : q<3^12) (b : j<3^12) (h : r q=r j) : q=j := by
  have v := index_same (n:=5+12*q) (m:=5+12*j) (by omega) (by omega) h
  rw [show (5+12*q)/12=q by omega,show (5+12*j)/12=j by omega] at v
  unfold Nat.ModEq at v
  rwa [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] at v

def splitAt (later : Bool) (q : ℕ) := FourthCard.split (5+12*q) later false

private theorem readings (q : ℕ) :
    let n := 5+12*q
    FourthCard.read (FourthCard.pick n 1) false = firstTree.read q ∧
    FourthCard.read (FourthCard.pick n 1) true = unionTree.read q ∧
    FourthCard.read (FourthCard.pick n 5) false = bothTree.read q ∧
    FourthCard.read (FourthCard.pick n 5) true = bothTree.read q := by
  let n := 5+12*q
  have mark : n%12=5 := by unfold n;omega
  let x := FourthCard.pick n 1
  let y := FourthCard.pick n 5
  obtain ⟨a,eq,ax⟩ := pick_facts mark (r:=1) (by decide) (by decide)
  obtain ⟨b,eq',bx⟩ := pick_facts mark (r:=5) (by decide) (by decide)
  have u : x%8=1 := by unfold x;clear * - ax;omega
  have v : y%8=5 := by unfold y;clear * - bx;omega
  have w : y%96≠77 := by unfold y;clear * - bx;omega
  have div : n/12=q := by unfold n;clear * - q;omega
  have p : x/12 ≡ q [MOD 3^12] := by rw [←div];exact index_same a mark eq
  have s : y/12 ≡ q [MOD 3^12] := by rw [←div];exact index_same b mark eq'
  have rep : 5+12*(x/12)=x := by change x%12=5 at a;clear * - a;omega
  have repr : 5+12*(y/12)=y := by change y%12=5 at b;clear * - b;omega
  have o := start_iff (x/12)
  rw [rep,first_period p] at o
  have f := union_iff (x/12) (by rw [rep];exact u)
  rw [rep,Fourth.periodic p] at f
  have t := stop_iff (y/12)
  rw [repr,if_pos v,both_period s] at t
  refine ⟨Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_⟩
  · exact (exact_read a false).trans ((on_odd a u).trans o.symm)
  · exact (exact_read a true).trans f.symm
  · exact (exact_read b false).trans t.symm
  exact (exact_read b true).trans ((even_cut b v).trans ((or_iff_left w).trans t.symm))

def changes (f t : Bool) := (range (3^12)).filter fun q =>
  splitAt false q=f ∧ splitAt true q=t

theorem totals : (changes false true).card=4011 ∧ (changes true false).card=16847 := by
  have calc1 : changes false true = records unionTree \ records bothTree ∧
      changes true false = (records unionTree ∩ records bothTree) \ records firstTree := by
    have point (q : ℕ) :
        (q ∈ changes false true ↔ q ∈ records unionTree \ records bothTree) ∧
        (q ∈ changes true false ↔ q ∈ (records unionTree ∩ records bothTree) \ records firstTree) := by
      obtain ⟨a,b,c,d⟩ := readings q
      simp only [changes,records,Finset.mem_filter,mem_sdiff,mem_inter]
      simp only [splitAt,FourthCard.split,a,b,c,d,
        bothTree,unionTree,Tree.both]
      generalize firstTree.read q = x
      generalize extraTree.read q = y
      generalize newTree.read q = z
      by_cases h : q∈range (3^12) <;> simp only [h] <;>
        cases x <;> cases y <;> cases z <;> decide
    exact ⟨Finset.ext fun q => (point q).1, Finset.ext fun q => (point q).2⟩
  rw [calc1.1,calc1.2]
  exact ⟨newly_open,newly_closed⟩

#print axioms FourthChanges.totals
end FourthChanges
