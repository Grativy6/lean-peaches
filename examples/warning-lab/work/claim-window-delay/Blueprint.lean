import FirstHit
import PriceTag

namespace Window.Delay
open Window.Narrow Window.Warning

-- Each level adds the candidates in [2^d, 2^(d+1)). The region
-- through halfway is already decided by the original contract.
def bandPlan (k d : ℕ) (rs : List ℕ) :=
  (rs.map (·+2^d)).filter fun n => 2*k+1<n

def band (k d : ℕ) := bandPlan k d (branches k d)

theorem band_iff {k : ℕ} (hk : 0<k) (d n : ℕ) :
    n∈band k d ↔ (2^d≤n ∧ n<2^(d+1)) ∧ 2*k+1<n ∧ 0<room k d (n%2^d) := by
  rw [band,bandPlan,List.mem_filter,List.mem_map,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨r,a,rfl⟩,large⟩
    obtain ⟨s,p⟩ := (branches_iff hk _ _).mp a
    rw [Nat.add_mod_right,Nat.mod_eq_of_lt s,pow_succ]
    exact ⟨⟨by omega,by omega⟩,large,p⟩
  · rintro ⟨⟨l,u⟩,large,p⟩
    have sm := Nat.mod_lt n (Nat.two_pow_pos d)
    have e := (two_halves _ _ u).resolve_left (by omega)
    exact ⟨⟨_,(branches_iff hk _ _).mpr ⟨sm,p⟩,e.symm⟩,large⟩

theorem band_keeps {k d n : ℕ} (hk : 0<k) (h : Extra n k) (large : 2*k+1<n)
    (l : 2^d≤n) (u : n<2^(d+1)) : n∈band k d := by
  have one := winning_change hk h l u
  have p := price_one k d (n%2^d)
  exact (band_iff hk _ _).mpr ⟨⟨l,u⟩,large,by omega⟩

theorem band_order {k : ℕ} (hk : 0<k) (d : ℕ) : (band k d).Pairwise (·<·) :=
  List.Pairwise.filter _ ((branch_order hk d).map _ (fun _ _ h => Nat.add_lt_add_right h _))

theorem band_number {k : ℕ} (hk : 0<k) (d : ℕ) :
    (band k d).length ≤ available k d := by
  rw [band,bandPlan]
  apply (List.length_filter_le _ _).trans
  rw [List.length_map]
  exact length_bound hk d

-- One pass. Carry the current branch addresses while accumulating the
-- ordered plan. The two result lists are produced without a power flag.
def prepare (k : ℕ) : ℕ → List ℕ × List ℕ
  | 0 => ([],[])
  | 1 => ([0],bandPlan k 0 [0])
  | d+2 =>
    let prev := prepare k (d+1)
    let layer := (Window.Narrow.splitAt d prev.1).filter (fun r => 0<weight k (d+1) r)
    (layer,prev.2 ++ bandPlan k (d+1) layer)

def plan (k L : ℕ) := (prepare k L).2

theorem prepare_ends (k d : ℕ) : (prepare k (d+1)).1=branches k d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [prepare,branches,ih]

theorem advance (k d : ℕ) : plan k (d+1)=plan k d ++ band k d := by
  cases d with
  | zero => rfl
  | succ d => simp only [plan,prepare,prepare_ends,band,branches]

theorem plan_range {k : ℕ} (hk : 0<k) {L n : ℕ} (m : n∈plan k L) :
    2*k+1<n ∧ n<2^L := by
  induction L with
  | zero => exact (List.not_mem_nil m).elim
  | succ d ih =>
    rw [advance,List.mem_append] at m
    rcases m with a|a
    · obtain ⟨u,v⟩ := ih a
      rw [pow_succ]
      omega
    obtain ⟨⟨_,b⟩,c,_⟩ := (band_iff hk _ _).mp a
    exact ⟨c,b⟩

theorem covers {k n : ℕ} (hk : 0<k) (h : Extra n k) (large : 2*k+1<n)
    {L : ℕ} (lt : n<2^L) : n∈plan k L := by
  induction L with
  | zero => omega
  | succ d ih =>
    rw [advance,List.mem_append]
    rcases lt_or_ge n (2^d) with l|l
    · exact .inl (ih l)
    · exact .inr (band_keeps hk h large l lt)

theorem order {k : ℕ} (hk : 0<k) (L : ℕ) : (plan k L).Pairwise (·<·) := by
  induction L with
  | zero => exact List.Pairwise.nil
  | succ d ih =>
    rw [advance,List.pairwise_append]
    exact ⟨ih,band_order hk _,fun _ m _ a =>
      (plan_range hk m).2.trans_le ((band_iff hk _ _).mp a).1.1⟩

theorem total {k : ℕ} (hk : 0<k) (L : ℕ) :
    (plan k L).length ≤ k*(L-(k.log2+1)) := by
  induction L with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    by_cases small : d≤k.log2
    · have none : plan k (d+1)=[] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro i h
        obtain ⟨a,b⟩ := plan_range hk h
        rw [pow_succ] at b
        have l := (Nat.le_log2 hk.ne').mp small
        omega
      rw [none,List.length_nil]
      exact Nat.zero_le _
    rw [advance,List.length_append,show d+1-(k.log2+1)=d-(k.log2+1)+1 by omega,Nat.mul_succ]
    exact Nat.add_le_add ih ((band_number hk _).trans (at_most k d))

end Window.Delay
