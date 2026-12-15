import SeventeenCuts

/-! A conditional bit at seventeen exact records. The receiver is answering
whether the sufficient test passes, not where a failed flow actually peaks. -/
namespace RingLab.Allowance
open CleanPeaches.CorpusReceipt

def exceptional (n b : ℕ) := decide (n+1 = boundary b 0) && splits.contains b

def extra (n p d : ℕ) := exceptional n (bill p d) && carry (bill p d) d

def read (n b : ℕ) (bit : Bool) : Bool :=
  decide (b = 0 ∨ b ≤ 400 ∧ n+bit.toNat < boundary b 0)

theorem read_exact (n p d : ℕ) :
    read n (bill p d) (extra n p d) = fits n p d := by
  by_cases zero : bill p d = 0
  · rw [zero_works n zero];simp [read,zero]
  by_cases hi : bill p d ≤ 400
  · have h := compress hi (show 2*d≤bill p d by unfold bill;omega)
    have key := cap_range (Nat.pos_of_ne_zero zero) hi n
    change fits n p d = true ↔ n < boundary (bill p d) d at key
    rw [Bool.eq_iff_iff,read,decide_eq_true_eq,key]
    have a : (carry (bill p d) d).toNat ≤ 1 := by cases carry (bill p d) d <;> decide
    by_cases s : n+1=boundary (bill p d) 0
    · have bit : extra n p d = carry (bill p d) d := by
        cases e : carry (bill p d) d with
        | false => simp [extra,e]
        | true =>
          obtain ⟨c,hc,_⟩ := (carry_iff _ _).mp e
          have m : bill p d ∈ splits := by
            rw [exact_splits,List.mem_map];exact ⟨(bill p d,c),hc,rfl⟩
          simp [extra,exceptional,s,m,e]
      rw [bit]
      omega
    have bit : extra n p d = false := by simp [extra,exceptional,s]
    rw [bit,Bool.toNat_false]
    omega
  simp [read,fits,hi,zero]

theorem no_addition {n p d : ℕ} (plain : exceptional n (bill p d) = false) :
    read n (bill p d) false = fits n p d := by
  simpa only [extra,plain,Bool.false_and] using read_exact n p d

theorem witness {b c : ℕ} (row : (b,c) ∈ cuts) :
    let n := boundary b 0 - 1
    bill (b-2*(c-1)) (c-1) = b ∧ bill (b-2*c) c = b ∧
    fits n (b-2*(c-1)) (c-1) = true ∧ fits n (b-2*c) c = false := by
  obtain ⟨start,enough,limit,left,right,_,pos⟩ := switch row
  have u : bill (b-2*(c-1)) (c-1) = b := by unfold bill;omega
  have v : bill (b-2*c) c = b := by unfold bill;omega
  refine ⟨u,v,?_,?_⟩
  · rw [cap_range (by omega) (by omega)]
    unfold free price
    rw [u]
    change boundary b 0 - 1 < boundary b (c-1)
    omega
  · rw [← Bool.not_eq_true,cap_range (by omega) (by omega)]
    unfold free price
    rw [v]
    change ¬boundary b 0 - 1 < boundary b c
    omega

theorem iff_needed (n b : ℕ) :
    exceptional n b = true ↔
    ∃ p d p' d', bill p d = b ∧ bill p' d' = b ∧ fits n p d ≠ fits n p' d' := by
  constructor
  · intro yes
    simp only [exceptional,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at yes
    obtain ⟨eq,h⟩ := yes
    rw [exact_splits,List.mem_map] at h
    obtain ⟨⟨r,c⟩,row,e⟩ := h
    change r=b at e
    subst r
    obtain ⟨u,v,good,bad⟩ := witness row
    exact ⟨_,_,_,_,u,v,by rw [show n=boundary b 0-1 by omega,good,bad];decide⟩
  · rintro ⟨p,d,p',d',a,a',bad⟩
    cases e : exceptional n b with
    | true => rfl
    | false =>
      have h := no_addition (p:=p) (d:=d) (n:=n) (by rw [a,e])
      have k := no_addition (p:=p') (d:=d') (n:=n) (by rw [a',e])
      rw [a] at h
      rw [a'] at k
      exact (bad (h.symm.trans k)).elim

structure Report where
  n : ℕ
  p : ℕ
  d : ℕ

def view (x : Report) := (x.n, bill x.p x.d)
def answer (x : Report) := fits x.n x.p x.d
def bit (x : Report) := extra x.n x.p x.d

theorem one_bit : Decodes view answer bit := by
  refine ⟨fun data => read data.val.1.1 data.val.1.2 data.val.2, ?_⟩
  exact fun x => read_exact x.n x.p x.d

theorem one_three_seven :
    view ⟨318,19,59⟩ = (318,137) ∧ view ⟨318,17,60⟩ = (318,137) ∧
    answer ⟨318,19,59⟩ = true ∧ answer ⟨318,17,60⟩ = false ∧
    bit ⟨318,19,59⟩ = false ∧ bit ⟨318,17,60⟩ = true := by decide +kernel

theorem no_empty : ¬ Decodes view answer (fun _ => ()) := by
  intro decoder
  obtain ⟨x,y,a,b,_⟩ := one_three_seven
  have bad := (decodes_iff _ _ _).mp decoder _ _ (x.trans y.symm) rfl
  rw [a,b] at bad
  contradiction

end RingLab.Allowance
