import ReservePrice
noncomputable section
namespace ThreeBudgets
open ClockAlgebra ClockRank Crossings ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents TileChoice AllFour Survival FourByThree OneFaded SpareWall ReservePrice
set_option maxHeartbeats 7000000
set_option maxRecDepth 8500

def bank (k : Nat) : List K :=
  List.replicate k 9 ++ List.replicate k 11 ++ List.replicate k 13 ++ List.replicate k 15
def five : List K := [1,5,9,15,21]

def LegalMenu (x y : List K) := (∀ z ∈ x, XWall z) ∧ (∀ z ∈ y, YWall z)
def HasPlan (n b t : Nat) :=
  ∃ x y : List K, LegalMenu x y ∧ Holds n b x y ∧ x.length+y.length≤t

theorem outside_law (s : List K) (p : s.Nodup) (live : ∀ z ∈ s, XWall z) (k : 3≤s.length) :
    Three (owns s) := by
  apply sorted_law
  intro a b _ _ _
  by_contra! h
  have sub : s ⊆ [a,b] := by
    intro z hz
    by_cases e : z=a
    · simp [e]
    · have f := h z ⟨live _ hz,hz⟩ e
      simp [f]
  have l := p.length_le_of_subset sub
  simp at l
  omega

theorem without_law (z : K) {v s : List K} (sub : v.Sublist s) (none : ¬owns v z) :
    v.Sublist (remove z s) := by
  have eq : remove z v = v := by
    apply List.filter_eq_self.mpr
    intro x hx
    apply decide_eq_true
    intro e;subst x;exact none hx
  have h : (remove z v).Sublist (remove z s) := sub.filter _
  rw [eq] at h
  exact h

theorem complement_law (k : Nat) (s : List K) (w : K) :
    copies w (List.replicate k w ++ s) = k + copies w s := by
  induction k with
  | zero => simp
  | succ k h => simp [List.replicate_succ,copies,h]; omega

theorem earlier_law (k : Nat) (s : List K) (w z : K) :
    copies w s ≤ copies w (List.replicate k z ++ s) := by
  induction k with
  | zero => simp
  | succ k h => simp only [List.replicate_succ,List.cons_append,copies];omega

theorem bank_law (k : Nat) (z : K) (tag : YWall z) : k ≤ copies z (bank k) := by
  unfold bank
  simp only [List.append_assoc]
  rcases tag with rfl|rfl|rfl|rfl
  · rw [complement_law];omega
  · apply le_trans _ (earlier_law _ _ _ 9)
    rw [complement_law];omega
  · apply le_trans _ (earlier_law _ _ _ 9)
    apply le_trans _ (earlier_law _ _ _ 11)
    rw [complement_law];omega
  · apply le_trans _ (earlier_law _ _ _ 9)
    apply le_trans _ (earlier_law _ _ _ 11)
    apply le_trans _ (earlier_law _ _ _ 13)
    have e := complement_law k [] 15
    simp at e
    omega

theorem labels_law (k : Nat) : ∀ z∈bank k, YWall z := by
  intro z h
  simp [bank] at h
  unfold YWall;tauto

theorem missing_one (v : List K) (bad : ¬EveryY (owns v)) :
    ∃ z, YWall z ∧ ¬owns v z := by
  by_contra! h
  apply bad
  exact ⟨h _ (by simp [YWall]),h _ (by simp [YWall]),h _ (by simp [YWall]),h _ (by simp [YWall])⟩

theorem plain_law (n b : Nat) (h : 8≤n) (s : List K) (unique : s.Nodup)
    (live : ∀ w∈s, XWall w) (many : b+3≤s.length) : Holds n b s (bank (b+1)) := by
  intro u v su sv size
  have ux := su.length_le
  have vy := sv.length_le
  apply TileChoice.enough_law n h
  · exact outside_law u (su.nodup unique) (fun z hz => live z (su.subset hz)) (by omega)
  · by_contra miss
    obtain ⟨z,t,m⟩ := missing_one v miss
    have f := (without_law _ sv m).length_le
    have e := (cost_law z (bank (b+1))).2.2
    have r := bank_law (b+1) z t
    omega

theorem five_law (w : K) : w ∈ five ↔ FiveX w := by simp [five,FiveX]
theorem five_valid : ∀ w∈five, XWall w := by
  intro w h
  rcases (five_law _).mp h with rfl|rfl|rfl|rfl|rfl <;> simp [XWall]

theorem fine_law (n b : Nat) (high : 12≤n) (l : 0<b) (h : b≤2) :
    Holds n b five (bank b) := by
  intro u v su sv size
  have ux := su.length_le
  have vy := sv.length_le
  have num : five.length=5 := rfl
  by_cases ok : EveryY (owns v)
  · exact TileChoice.enough_law n (by omega) _ _ (outside_law u (su.nodup (by norm_num [five]))
        (fun z hz => five_valid z (su.subset hz)) (by omega)) ok
  obtain ⟨z,t,m⟩ := missing_one v ok
  have f := without_law _ sv m
  have bnd := f.length_le
  have e := (cost_law z (bank b)).2.2
  have r := bank_law b z t
  have ax : u=five := su.eq_of_length (by omega)
  have ay := f.eq_of_length (by omega)
  subst u v
  have used (w : K) (k : YWall w) (s : w≠z) : owns (remove z (bank b)) w := by
    have nb : b≠0 := by omega
    simp [owns,remove,bank,s,nb];unfold YWall at k;tauto
  intro p q d good x y
  apply Survival.losesY_law n high z p q d good
  · exact fun w a => x w ⟨a.1,(five_law _).mpr a.2⟩
  · exact ⟨fun a => y.1 (used _ (by simp [YWall]) a.2),
      fun a => y.2.1 (used _ (by simp [YWall]) a.2),
      fun a => y.2.2.1 (used _ (by simp [YWall]) a.2),
      fun a => y.2.2.2 (used _ (by simp [YWall]) a.2)⟩

def cheapest (n b : Nat) : Nat :=
  if n≤11 then 5*b+7 else if b=0 then 7 else if b=1 then 9 else 13

theorem price_bound {n b : Nat} (h : b≤2) (x y : List K) (ok : Holds n b x y) :
    8 ≤ n ∧ cheapest n b ≤ x.length+y.length := by
  obtain ⟨g,a,c,d⟩ := bounds_law ok
  refine ⟨(wide_law ok).1,?_⟩
  unfold cheapest;split_ifs <;> omega

theorem direct_law (n b : Nat) (g : 8≤n) (h : b≤2) : HasPlan n b (5*b+7) := by
  let s := if b=0 then ([1,5,9] : List K) else if b=1 then [1,5,9,15] else five
  have each : ∀ w∈s, XWall w := by
    intro w hw
    apply five_valid
    unfold s at hw
    split_ifs at hw <;> simp only [five,List.mem_cons,List.not_mem_nil] at hw ⊢ <;> tauto
  have unique : s.Nodup := by unfold s;split_ifs <;> norm_num [five]
  have len : s.length=b+3 := by unfold s;split_ifs <;> simp [five] <;> omega
  refine ⟨s,bank (b+1),⟨each,labels_law _⟩,plain_law n b g s unique each len.ge,?_⟩
  simp [bank,len];omega

theorem budget_law (n b t : Nat) (h : b≤2) :
    HasPlan n b t ↔ 8≤n ∧ cheapest n b ≤ t := by
  constructor
  · rintro ⟨x,y,_,ok,g⟩
    have e := price_bound h x y ok
    exact ⟨e.1,le_trans e.2 g⟩
  · rintro ⟨g,price⟩
    have direct (w : 5*b+7 ≤ t) : HasPlan n b t := by
      obtain ⟨x,y,m,k,u⟩ := direct_law n b g h
      exact ⟨x,y,m,k,le_trans u w⟩
    by_cases small : n≤11
    · exact direct (by simpa [cheapest,small] using price)
    by_cases none : b=0
    · exact direct (by simpa [cheapest,small,none] using price)
    refine ⟨five,bank b,⟨five_valid,labels_law _⟩,fine_law n b (by omega) (by omega) h,?_⟩
    simp [cheapest,small,none] at price
    simp [five,bank]
    split_ifs at price <;> omega

theorem no_repeat_law {n : Nat} {x y : List K} (nd : y.Nodup) : ¬ Holds n 2 x y := by
  intro h
  have single (v : K) (u : List K) (a : u.Nodup) : copies v u ≤ 1 := by
    induction u with
    | nil => exact Nat.zero_le _
    | cons z ys ih =>
      obtain ⟨f,other⟩ := List.nodup_cons.mp a
      by_cases e : z=v
      · subst z
        have g : remove v ys = ys := List.filter_eq_self.mpr (fun t ht => decide_eq_true (fun eq => f (eq ▸ ht)))
        have u := (cost_law v ys).2.2
        rw [g] at u
        simp [copies];omega
      · simp [copies,e,ih other]
  obtain ⟨_,_,a,b⟩ := original_law n
  have fail := double_law h 9 11 13 15 (by norm_num) a b (fun _ k => k)
  have p := single 9 y nd
  have q := single 11 y nd
  omega
end ThreeBudgets
