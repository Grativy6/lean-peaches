import BlockCount

namespace ReturnRoad
open PrimeWorkshop.Handle PrimeWorkshop.Column TwoMore

-- Tag zero is the universal hit decoder, with 1 reserved for 5.
-- Each additional tag names the start of a joined pair of bands.
def readAt (t : ℕ) :=
  if t=0 then exceptOne 5 else interpret t (nxt (nxt t)-1)

theorem short {s : ℕ} (pos : 0 < s) (lo : s<7) : send s ∈ ({1,2,6} : Finset ℕ) := by
  rw [send,last,small_next (by omega : s<29)]
  interval_cases s <;> decide +kernel

def WorksTo (j : ℕ) (f t : ℕ → ℕ) (L : Finset ℕ) : Prop :=
  L.card ≤ 3+j ∧ (insert 0 (L.image t)).card ≤ 1+j ∧
  (∀ i ∈ L, i < start j) ∧ (∀ i, start j ≤ i → t i = 0) ∧
  ∀ x : Case, ask x < start j → clear x →
    f (ask x) ∈ L ∧ good (fun i => readAt (t i)) x (f (ask x))

theorem joined (j : ℕ) : ∃ f t L, WorksTo j f t L := by
  induction j with
  | zero =>
    have E : start 0=7 := greedy_endpoints.2.2.2.1
    refine ⟨send,fun _ => 0,{1,2,6},by decide,by decide,?_,fun _ _ => rfl,?_⟩
    · rw [E];decide +kernel
    · intro x hi clean
      rw [E] at hi
      exact ⟨short (query_first x).1.1 hi, gap_read x clean⟩
  | succ j ih =>
    obtain ⟨f,t,L,size,tags,below,afterL,ok⟩ := ih
    let a := start j
    let i := nxt (nxt a) - 1
    have A : 7 ≤ a := (starts_prime j).1
    have h1 : a<nxt a := (after a).1
    have h2 : nxt a<nxt (nxt a) := (after _).1
    have ai : a ≤ i := by unfold i;omega
    have bound : i ≤ PrimeWorkshop.Column.limit a := (pair_end (by omega : 6 ≤ a)).ge
    have E : start (j+1) = i+1 := by rw [step]; change nxt (nxt a)=i+1; unfold i; omega
    let t' := fun v => if v=i then a else t v
    refine ⟨fun s => if s < a then f s else i,t',insert i L,?_,?_,?_,?_,?_⟩
    · exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ size)
    · have sub : insert 0 ((insert i L).image t') ⊆ insert a (insert 0 (L.image t)) := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · simp
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
        by_cases eq : q=i
        · simp [t',eq]
        · have mem := Finset.mem_image_of_mem t ((Finset.mem_insert.mp hq).resolve_left eq)
          exact (show t' q = t q by simp [t',eq]).symm ▸
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem mem)
      exact (Finset.card_le_card sub).trans
        ((Finset.card_insert_le ..).trans (Nat.succ_le_succ tags))
    · intro v hv
      rw [E]
      rcases Finset.mem_insert.mp hv with rfl | hv
      · omega
      · have : v<a := below _ hv
        omega
    · intro v hv
      rw [E] at hv
      simp [t',show v≠i by omega,afterL v (by change a≤v;omega)]
    · intro x hi clean
      rw [E] at hi
      by_cases low : ask x < a
      · obtain ⟨m,g⟩ := ok x low clean
        have y : f (ask x) < a := below _ m
        have r := y.trans_le ai
        refine ⟨by simp [low,m],?_⟩
        simpa only [good,t',ite_eq_left low,ite_eq_right r.ne] using g
      · have g := serve (not_lt.mp low) (Nat.le_of_lt_succ hi) bound clean
        refine ⟨by simp [low],?_⟩
        simpa [good,t',readAt,low,show a≠0 by omega,i] using g

end ReturnRoad
