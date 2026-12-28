import SpareWall
noncomputable section
namespace ReservePrice
open ClockAlgebra ClockRank Crossings ConicClock WallTimes TimeBoxes ClockFaces ThreeKnots FourY ThreeX Secants Parabola FewValues PickEvents TileChoice AllFour Survival FourByThree OneFaded SpareWall
set_option maxHeartbeats 7000000
set_option maxRecDepth 8500

def Holds (n budget : Nat) (x y : List K) :=
  ∀ u v, u.Sublist x → v.Sublist y →
    x.length + y.length ≤ u.length + v.length + budget → Decides n (owns u) (owns v)

def copies (z : K) : List K → Nat
  | [] => 0
  | a::s => (if a=z then 1 else 0) + copies z s

def remove (z : K) (s : List K) := s.filter (fun t => decide (t≠z))

theorem cost_law (z : K) (s : List K) :
    (remove z s).Sublist s ∧ ¬owns (remove z s) z ∧
    (remove z s).length + copies z s = s.length := by
  refine ⟨List.filter_sublist,by simp [owns,remove],?_⟩
  induction s with
  | nil => rfl
  | cons a s ih =>
    by_cases h : a=z <;> simp [remove,copies,h] at * <;> omega

theorem less_law (a b : K) (s : List K) :
    copies b (remove a s) ≤ copies b s ∧ (¬ owns s b → ¬ owns (remove a s) b) := by
  refine ⟨?_,fun k h => k ((cost_law _ _).1.subset h)⟩
  induction s with
  | nil => exact le_rfl
  | cons x s ih =>
    by_cases e : x=a <;> simp [remove,copies,e] at * <;> omega

theorem bill_law (s : List K) :
    copies 9 s + copies 11 s + copies 13 s + copies 15 s ≤ s.length := by
  induction s with
  | nil => exact le_rfl
  | cons x xs ih =>
    by_cases p : x=9
    · subst x;norm_num [copies]; omega
    by_cases q : x=11
    · subst x;norm_num [copies]; omega
    by_cases r : x=13
    · subst x;norm_num [copies]; omega
    by_cases t : x=15
    · subst x;norm_num [copies]; omega
    simp [copies,p,q,r,t];omega

theorem wide_law {n b : Nat} {x y : List K} (h : Holds n b x y) :
    8 ≤ n ∧ b+3 ≤ x.length := by
  have t := h (x.drop b) y (List.drop_sublist _ _) (.refl _) (by rw [List.length_drop];omega)
  have m := width_law _ (AllFour.horizontal_law _ _ _ t)
  rw [List.length_drop] at m
  exact ⟨AllFour.places_law _ _ _ t,by omega⟩

theorem omitted_law {n b : Nat} {x y : List K} (h : Holds n b x y)
    (z : K) (tag : YWall z) (cheap : copies z y ≤ b) :
    12 ≤ n ∧ 5 + (b - copies z y) ≤ x.length := by
  obtain ⟨s,g,e⟩ := cost_law z y
  have t := h (x.drop (b-copies z y)) (remove z y) (List.drop_sublist _ _) s
     (by rw [List.length_drop];omega)
  have lack : ¬EveryY (owns (remove z y)) := by
    rintro ⟨a,c,d,f⟩;apply g;rcases tag with rfl|rfl|rfl|rfl <;> assumption
  have need := extend_law _ (AllFour.horizontal_law _ _ _ t) (missing_law _ _ _ t lack)
  rw [List.length_drop] at need
  by_cases k : n≤11
  · exact (lack (AllFour.vertical_law _ k _ _ t)).elim
  exact ⟨by omega,by omega⟩

theorem double_law {n b : Nat} {x y : List K} (h : Holds n b x y)
    (i j k l : K) (kl : k<l) (hk : HasY n k) (hl : HasY n l)
    (cover : ∀ z, YWall z → z=i ∨ z=j ∨ z=k ∨ z=l) :
    b < copies i y + copies j y := by
  by_contra! small
  obtain ⟨a,m,g⟩ := cost_law i y
  obtain ⟨d,t,w⟩ := cost_law j (remove i y)
  have lower := (less_law i j y).1
  have e := h x _ (.refl _) (d.trans a) (by omega)
  apply OneFaded.miss_law _ _ _ k l kl hk hl _ e
  intro z ok u
  rcases cover z ok with rfl|rfl|s
  · exact ((less_law j _ _).2 m u).elim
  · exact (t u).elim
  · exact s


theorem bounds_law {n b : Nat} {x y : List K} (h : Holds n b x y) :
    (n ≤ 11 → 5*b+7 ≤ x.length+y.length) ∧
    (b=0 → 7≤x.length+y.length) ∧ (b=1 → 9≤x.length+y.length) ∧
    (b=2 → 13≤x.length+y.length) := by
  obtain ⟨r9,r11,r13,r15⟩ := original_law n
  have bill := bill_law y
  have width := (wide_law h).2
  have o9 := omitted_law h 9 (by simp [YWall])
  have o11 := omitted_law h 11 (by simp [YWall])
  have o13 := omitted_law h 13 (by simp [YWall])
  have o15 := omitted_law h 15 (by simp [YWall])
  have c9_11 := double_law h 9 11 13 15 (by norm_num) r13 r15 (by unfold YWall;intros;tauto)
  have c9_13 := double_law h 9 13 11 15 (by norm_num) r11 r15 (by unfold YWall;intros;tauto)
  have c9_15 := double_law h 9 15 11 13 (by norm_num) r11 r13 (by unfold YWall;intros;tauto)
  have c11_13 := double_law h 11 13 9 15 (by norm_num) r9 r15 (by unfold YWall;intros;tauto)
  have c11_15 := double_law h 11 15 9 13 (by norm_num) r9 r13 (by unfold YWall;intros;tauto)
  have c13_15 := double_law h 13 15 9 11 (by norm_num) r9 r11 (by unfold YWall;intros;tauto)
  refine ⟨?_,?_,?_,?_⟩
  · intro hlow
    have m9 : b < copies 9 y := by by_contra! g;have t := (o9 g).1;omega
    have m11 : b < copies 11 y := by by_contra! g;have t := (o11 g).1;omega
    have m13 : b < copies 13 y := by by_contra! g;have t := (o13 g).1;omega
    have m15 : b < copies 15 y := by by_contra! g;have t := (o15 g).1;omega
    omega
  · intro h0
    subst b
    by_cases t9 : copies 9 y ≤ 0
    · have e := (o9 t9).2;omega
    by_cases t11 : copies 11 y ≤ 0
    · have e := (o11 t11).2;omega
    by_cases t13 : copies 13 y ≤ 0
    · have e := (o13 t13).2;omega
    by_cases t15 : copies 15 y ≤ 0
    · have e := (o15 t15).2;omega
    omega
  · intro h1
    subst b
    by_cases t9 : copies 9 y ≤ 1
    · have e := (o9 t9).2;omega
    by_cases t11 : copies 11 y ≤ 1
    · have e := (o11 t11).2;omega
    by_cases t13 : copies 13 y ≤ 1
    · have e := (o13 t13).2;omega
    by_cases t15 : copies 15 y ≤ 1
    · have e := (o15 t15).2;omega
    omega
  · intro h2
    subst b
    by_cases t9 : copies 9 y ≤ 2
    · have e := (o9 t9).2;omega
    by_cases t11 : copies 11 y ≤ 2
    · have e := (o11 t11).2;omega
    by_cases t13 : copies 13 y ≤ 2
    · have e := (o13 t13).2;omega
    by_cases t15 : copies 15 y ≤ 2
    · have e := (o15 t15).2;omega
    omega
end ReservePrice
