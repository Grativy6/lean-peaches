import NineLimits

namespace FourQuestions
open Window.Warning

def hit (n k : ℕ) := 2≤k ∧ k≤9 ∧ Extra n k
def digit (i n : ℕ) := n/2^i%2
def low (n : ℕ) := n%16
def up (n : ℕ) := n/2%16
def key (b : ℕ) := if b%2=0 then 2 else if b<5 then 8+b/2 else b/2
def row (v : ℕ) := if v=13 then 90 else 2*v+1
def limit (v : ℕ) := if v=13 then 2 else if v=11 then 3 else v

theorem recover (n k : ℕ) (ok : hit n k) :
    key (low n)=k ∧ row (up n)=n ∧ limit (up n)=k := by
  obtain ⟨a,b,h⟩ := ok
  have eq := (halfway_exceptions n k a b).mp h
  unfold key low row up limit
  rcases eq with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · interval_cases k <;> decide
  · decide
  · decide

theorem shorter : hit 7 3 ∧ hit 23 3 ∧ 7≠(23:ℕ) ∧ low 7=low 23 := by
  exact ⟨⟨by decide,by decide,halfway 3⟩,
    ⟨by decide,by decide,(three_iff 23).mpr (Or.inr rfl)⟩,by decide,rfl⟩

-- If i is the first question, the next two answers can be any four
-- outcomes, chosen as a function of the whole row.
def enough (i : ℕ) (f : ℕ → ℕ) :=
  (∀ n k, hit n k → f n<4) ∧
  ∀ x a y b, hit x a → hit y b → digit i x=digit i y → f x=f y → a=b

def group : ℕ → List (ℕ × ℕ)
  | 1 => [(90,2),(7,3),(11,5),(15,7),(19,9)]
  | 2 => [(90,2),(9,4),(11,5),(17,8),(19,9)]
  | 3 => [(90,2),(9,4),(11,5),(13,6),(15,7)]
  | _ => [(5,2),(7,3),(9,4),(11,5),(13,6)]

def answer : ℕ → ℕ
  | 0 | 1 | 3 => 1
  | _ => 0

theorem column (i : ℕ) :
    (group i).length=5 ∧ ((group i).map Prod.snd).Nodup ∧
    ∀ p∈group i, hit p.1 p.2 ∧ digit i p.1=answer i := by
  have iffhit (n k : ℕ) : hit n k ↔ 2≤k ∧ k≤9 ∧
      (n=2*k+1 ∨ (k=2 ∧ n=90) ∨ (k=3 ∧ n=23)) := by
    unfold hit
    exact and_congr_right fun a => and_congr_right fun b => halfway_exceptions n k a b
  by_cases small : i≤3
  · interval_cases i <;>
      simp only [group,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,iffhit,answer] <;>
      decide
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 4 ≤ i)
    rw [Nat.add_comm]
    have off (n : ℕ) (lt : n<16) : digit (j+4) n=0 := by
      unfold digit
      rw [Nat.div_eq_of_lt (lt.trans_le (Nat.pow_le_pow_right (by decide)
        (by omega : 4≤j+4) : 2^4≤2^(j+4)))]
    have h : group (j+4)=group 0 := by rfl
    rw [h,show answer (j+4)=0 by rfl]
    simp only [group,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,iffhit]
    rw [off 5 (by decide),off 7 (by decide),off 9 (by decide),off 11 (by decide),off 13 (by decide)]
    decide

theorem lower (i : ℕ) (f : ℕ → ℕ) : ¬enough i f := by
  rintro ⟨size,read⟩
  obtain ⟨len,nd,g⟩ := column i
  have nodup : ((group i).map (fun p => f p.1)).Nodup := by
    apply List.Nodup.map_on _ (List.Nodup.of_map Prod.snd nd)
    intro p hp q hq same
    apply List.inj_on_of_nodup_map nd hp hq
    exact read _ _ _ _ (g p hp).1 (g q hq).1 ((g p hp).2.trans (g q hq).2.symm) same
  have incl : (group i).map (fun p => f p.1) ⊆ List.range 4 := by
    intro x h
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (size _ _ (g p m).1)
  have := nodup.length_le_of_subset incl
  rw [List.length_map,len,List.length_range] at this
  omega

end FourQuestions
