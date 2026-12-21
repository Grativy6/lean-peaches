import Maximin
import Stationary
import Observable

/- Implement the ordinary trigger from an aggregate table. Two
   populated one-change rows born since reset have the same count,
   different last dates and the same quiet prefix. A simultaneous
   change would give them the very same clocks. -/
noncomputable section
namespace Flag
open Pattern Flow Reserve Erasure GapWord Earned
variable {w : Rates} {N n j D : ℕ}

def seen (M : Clock) (N n : ℕ) :=
  ∃ r s, N<r ∧ r<s ∧ s≤n ∧ 0<M n r 1 ∧ 0<M n s 1

theorem at_one (w : Rates) (n r : ℕ) (p : 0<r) : cell w n r 1 = w n r := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  simp [cell,ways]

theorem flag_time (f : full w n) : seen (cell w) N n ↔ N+2≤n := by
  constructor
  · rintro ⟨r,s,a,b,c,_,_⟩
    omega
  intro l
  exact ⟨N+1,N+2,by omega,by omega,l,
    by rw [at_one w _ _ (by omega)];exact f _ (by omega),
    by rw [at_one w _ _ (by omega)];exact f _ l⟩

theorem warning_iff : risk 0 N n ↔ N+2 ≤ n := by
  refine ⟨earliest,fun h => ?_⟩
  let p := List.replicate N false
  let a := List.replicate (n-N-2) false
  have l : (a++p).length+2=n := by simp [a,p];omega
  have len (e) : ((Loss.swap 0 e ++ a) ++ p).length = n := by
    rw [List.append_assoc,List.length_append,Futures.length]
    omega
  refine ⟨p,_,_,List.length_replicate,len true,len false,?_,?_⟩
  · rw [List.append_assoc,List.append_assoc]
    intro old
    have g := (Loss.forced (show (Loss.swap 0 true).length =
        (Loss.swap 0 false).length by decide) (Futures.distinct 0) old).1
    rw [Futures.length] at g
    omega
  rw [List.append_assoc,List.append_assoc]
  exact Futures.agree (a++p) 1

/-- Testable in the present table using the reset mark N. -/
def rule (w : Rates) (N : ℕ) :=
  Law w ∧ full w N ∧ ∀ n, N≤n → ∀ j, light w n j →
    (¬seen (cell w) N n → w (n+1) (n+1)=w n j/2) ∧
    (seen (cell w) N n → w (n+1) (n+1)=w n j)

theorem after_empty (h : Law w) (m : light w n j) (e : ¬full w n) :
    w n j=0 ∧ w (n+1) (n+1)=0 := by
  unfold full at e
  push Not at e
  obtain ⟨i,p,low⟩ := e
  have z := le_antisymm ((m.2 i p).trans low) (h.nonneg _ _ m.1)
  have p₀ := h.nonneg (n+1) j (m.1.trans (Nat.le_succ _))
  exact ⟨z,by linarith only [z,Flow.split h n j m.1,h.nonneg (n+1) (n+1) le_rfl,p₀]⟩

theorem equivalent : rule w N ↔ balanced w 0 N := by
  unfold rule balanced
  apply and_congr_right
  intro law
  apply and_congr_right
  intro _
  refine forall_congr' fun i => forall_congr' fun _ => forall_congr' fun r =>
    forall_congr' fun m => ?_
  by_cases e : full w i
  · rw [flag_time e,warning_iff]
  obtain ⟨z,q⟩ := after_empty law m e
  simp [z,q]

theorem exists_unique (h : Law w) (f : full w N) :
    ∃ v, same w v N ∧ rule v N ∧
      ∀ u, same w u N → rule u N → Stationary.sameTable v u := by
  obtain ⟨v,s,c⟩ := Actuate.exists_rule h f 0
  refine ⟨v,s,equivalent.mpr c,fun u q r => Actuate.unique c (equivalent.mp r) ?_⟩
  intro i l
  rw [s.2 N le_rfl i l,q.2 N le_rfl i l]

theorem stops_here (h : rule w N) : stops w (N+3) :=
  Erasure.stop (controls (equivalent.mp h))

theorem on_minimum (h : optimal w 0 N D) (pos : 0<N) : rule w N :=
  equivalent.mpr (Maximin.minimum_online h pos)

/-- Reading the trigger through the original observable table, with
    no assumption that individual history assignments can be inspected. -/
theorem actual {M : Clock} (g : Observable.Rule M) : seen M N n ↔ seen (cell (rates M)) N n := by
  have e := Observable.represent g.support g.local_balance
  constructor
  · rintro ⟨r,s,a,b,c,u,v⟩
    exact ⟨r,s,a,b,c,by rwa [← e _ _ _ (b.le.trans c)],by rwa [← e _ _ _ c]⟩
  rintro ⟨r,s,a,b,c,u,v⟩
  exact ⟨r,s,a,b,c,by rwa [e _ _ _ (b.le.trans c)],by rwa [e _ _ _ c]⟩

end Flag
