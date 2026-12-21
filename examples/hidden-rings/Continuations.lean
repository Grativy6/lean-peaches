import Redirect
import TwiceAround

/- Empty slots cannot hide a missing history. Every past, including
   the all-changes one, must reach a *supported*, mixed terminal ring. -/
noncomputable section
namespace Continuations
open GapWord Hidden Pattern TwoEnds Actual Redirect SplitTree
variable {n m h : ℕ} {μ : Tree} {s : Tree} {w : Rates}

def covers (n h : ℕ) (μ : Tree) :=
  ∀ p : Word, p.length=n → ∃ q : Word, (true::q++p).length=h ∧
    false∈q++p ∧ 0<μ (true::q++p)

theorem length_bound (c : covers n h μ) : n+1<h := by
  obtain ⟨q,u,v,_⟩ := c (List.replicate n true) (by simp)
  have q0 : q≠[] := by intro e; simp [e] at v
  have z := List.length_pos_of_ne_nil q0
  simp only [List.length_append,List.length_cons,List.length_replicate] at u
  omega

theorem shorter (c : covers n h μ) (l : m≤n) : covers m h μ := by
  intro p t
  let a := List.replicate (n-m) false
  obtain ⟨q,u,v,r⟩ := c (a++p) (by simp [a,t,Nat.sub_add_cancel l])
  exact ⟨q++a,by simpa using u,by simpa using v,by simpa using r⟩

theorem standard (live : 0<w (n+2) (n+2)) : covers n (n+2) (weight w) := by
  intro p t
  exact ⟨[false],by simp [t],by simp,by simpa [weight,last,t] using live⟩

theorem split_works (h : Split n s) (live : 0<w (n+2) (n+2)) :
    covers n (n+2) (tree n s w) := by
  intro p t
  by_cases q : s p = 1
  · have gap : false ∈ p := by
      by_contra missing
      have all : changes p=p.length := by
        rw [gap_count,List.count_eq_length]
        intro b d
        cases b
        · contradiction
        rfl
      have z := locked h p (.inr all)
      exact zero_ne_one (z.symm.trans q)
    refine ⟨[true],by simp [t],by simp [gap],?_⟩
    change 0 < tree n s w (true::true::p)
    rw [last_two h t,q]
    exact mul_pos (by norm_num) live
  refine ⟨[false],by simp [t],by simp,?_⟩
  change 0 < tree n s w (true::false::p)
  rw [last_two h t]
  apply mul_pos _ live
  rcases h.unit p with z|z|z
  · norm_num [z]
  · norm_num [z]
  contradiction

theorem clears (odd : (n+2)%2=1) (w : Rates) :
    reads (n+2) (tree n (BalanceCell.shift odd) w) := by
  apply freedom.mpr
  intro x root live
  by_contra cycle
  let e := x (Fin.succ (0 : Fin (n+1)))
  let p := List.ofFn fun i : Fin n => x i.succ.succ
  have len : p.length=n := List.length_ofFn
  have exact_word : List.ofFn x=true::e::p := by
    rw [List.ofFn_succ,root.1,List.ofFn_succ]
  have wrap : SwapBits.wrap n e p=x := by rw [SwapBits.wrap,← exact_word,unpack]
  have deny : Partners.repeated n e p := by
    rw [Partners.repeated,wrap]
    exact ⟨root,cycle⟩
  rw [exact_word,last_two (arranged odd) len,BalanceCell.refuse odd len deny] at live
  have cancel (b : Bool) : (1+(if b then (1:ℝ) else -1)*(if b then -1 else 1))=0 := by
    cases b <;> norm_num
  rw [cancel,zero_mul] at live
  exact lt_irrefl _ live

theorem success (odd : (n+2)%2=1) {D : ℕ} (a : present w (n+1) D) :
    ∃ μ, Shows μ w ∧ counted μ (n+2) D ∧
      (∀ p : Word, p.length≤n → μ p=weight w p) ∧ covers n (n+2) μ ∧ reads (n+2) μ := by
  have h := arranged odd
  exact ⟨_,keeps a.1 h,Redirect.units h a.2.1,
    past h,split_works h a.2.2.2,clears odd w⟩

end Continuations
