import TenSteps

/- Replayed deductions of Stripes.Deep for the wider budget.
   Derived from Room A's Gen 1 files, 23 December 2026.
   See carry.py for every selection and name change. No original definition
   of a state, verdict, observation, index or sum changes here. -/
noncomputable section
namespace Stripes.Deep

-- DeepFork.lean
section
open Stripes.Continue Center Density Frequency Moments Polynomial
variable {x a n p d m N k y h q i j : ℕ}

theorem Live.layer_wide (b : Live k a n p d m y) (r : Wider a d p m N) :
    a ≤ min k N ∧ ∃ s, Layer (rest a d (min k N)) s 0 ∧
      Layer (onDisk y m (poly k a d N)) (s+baseOrder d p+2*m) 2 := by
  obtain ⟨low,s,unit,start⟩ := b.root.parent r.cover r.short
  have degree := wide_index b.root r b.odd b.bound
  rw [b.here] at degree
  exact ⟨low,s,unit,carried start b.bound (Nat.succ.inj degree)⟩

theorem Live.minimum_wide (b : Live k a n p d m y) (r : Wider a d p m N) :
    test k a d p N m y 0 ∧ test k a d p N m (y+2^m) 0 := by
  obtain ⟨le,s,unit,held⟩ := b.layer_wide r
  have all (i : ℕ) (odd : Odd (y+2^m*i)) : test k a d p N m (y+2^m*i) 0 := by
    apply (test_node le r.short unit p 0 odd).mp
    have dv := Polynomial.eval_dvd (x:=(i:ℤ)) held.divides
    rwa [eval_C] at dv
  exact ⟨by simpa using all 0 (by simpa using b.odd),
    by simpa using all 1 (by simpa using odd_right b.odd b.pos)⟩

theorem Live.decision_wide (b : Live k a n p d m y) (r : Wider a d p (m+1) N) :
    0 < indexAt k a d (m+1) y ∧ 0 < indexAt k a d (m+1) (y+2^m) ∧
    Branch (test k a d p N m y 1) (test k a d p N m (y+2^m) 1)
      (test k a d p N m y 2) (test k a d p N m (y+2^m) 2)
      (indexAt k a d (m+1) y-1) (indexAt k a d (m+1) (y+2^m)-1) := by
  have lt := b.bound
  have odd := odd_right b.odd b.pos
  have l := wide_index b.root r b.odd (by rw [pow_succ];omega)
  have h := wide_index b.root r odd (by rw [pow_succ];omega)
  refine ⟨by omega,by omega,?_⟩
  obtain ⟨le,s,unit,held⟩ := b.layer_wide (r.earlier (Nat.le_succ _))
  have w := branch held
  have left (q : ℕ) := test_node le r.short unit p q (i:=0) (m:=m) (y:=y) (by simpa using b.odd)
  have right (q : ℕ) := test_node le r.short unit p q (i:=1) (m:=m) (y:=y) (by simpa using odd)
  simp only [mul_zero,mul_one,add_zero] at left right
  rw [left,right,left,right,nesting,nesting,mul_zero,mul_one,add_zero] at w
  rwa [← l,← h,Nat.add_sub_cancel,Nat.add_sub_cancel]

end

-- DeepWords.lean
section
open Stripes.Continue Center Density Frequency Moments Polynomial
variable {x a n p d m N k y q u v : ℕ}

theorem lift_word_wide (t : Transfer x a n p d) (r : Wider a d p m N)
    (pos : 1 ≤ m) (odd : Odd y) (low : test x a d p N m y 0) :
    ∃ u < 4, ∀ k, k%2^(widthAt d m)=x%2^(widthAt d m) →
      (test k a d p N m y 1 ↔ highBits k (widthAt d m)%2=u%2) ∧
      (test k a d p N m y 2 ↔ highBits k (widthAt d m)=u) := by
  obtain ⟨i,eq⟩ := odd
  have hy : y=1+2*i := by omega
  obtain ⟨z,_,rem,hit⟩ := t.lift r.cover r.short i (2*m)
  have yes : test z a d p N m y 2 := by
    rw [test,hy,show baseOrder d p+2*m+2=baseOrder d p+2+2*m by omega]
    exact hit
  have agree (k j : ℕ) (hk : k%2^d=x%2^d) (small : j ≤ 2) :
      test k a d p N m y j ↔ z%2^(widthAt d m+j)=k%2^(widthAt d m+j) := by
    have same := rem.trans hk.symm
    have cost := (t.move rem.symm).same_bits (fits t r.cover) r.short
      (show Odd y from ⟨i,eq⟩) same (2*(m-1)+j)
    rw [← Nat.add_assoc d,← widthAt,
      show baseOrder d p+2+(2*(m-1)+j)=baseOrder d p+2*m+j by omega] at cost
    rw [← cost]
    have good : test z a d p N m y j := yes.of_le (by omega)
    exact ⟨fun h => h.sub good,fun h => by simpa [test] using h.add good⟩
  have fixed := (agree x 0 rfl (by decide)).mp low
  rw [Nat.add_zero] at fixed
  refine ⟨highBits z (widthAt d m),Nat.mod_lt _ (by decide),fun k hk => ?_⟩
  have w := fixed.trans hk.symm
  have pre := trim (width_base d m) hk
  rw [agree k 1 pre (by decide),agree k 2 pre (by decide),digit_agree w,digit_agree w,
    low_bits,low_bits]
  exact ⟨eq_comm,eq_comm⟩

theorem Band.rule_wide (b : Band x a n p d m y) (r : Wider a d p (m+1) N) :
    ∃ u v, Rule x a d m y u v := by
  have now := b x rfl
  have earlier := r.earlier (Nat.le_succ _)
  have min := now.minimum_wide earlier
  obtain ⟨u,lt,left⟩ := lift_word_wide now.root earlier now.pos now.odd min.1
  obtain ⟨v,gt,right⟩ := lift_word_wide now.root earlier now.pos (odd_right now.odd now.pos) min.2
  refine ⟨u,v,lt,gt,fun k hk => ?_⟩
  obtain ⟨l,h,row⟩ := (b k hk).decision_wide r
  exact decode l h row (left k hk).1 (right k hk).1 (left k hk).2 (right k hk).2

end

-- DeepClass.lean
section
open Stripes.Continue Center Density Frequency Moments Polynomial
variable {x a n p d m N k y h q i j : ℕ}

theorem Band.pair_wide (b : Band x a n p d m y) (r : Wider a d p (m+1) N)
    (same : k%2^(widthAt d (m+1))=x%2^(widthAt d (m+1))) :
    pairAt k a d m y=pairAt x a d m y := by
  obtain ⟨u,v,rule⟩ := b.rule_wide r
  rw [width_next _ (b x rfl).pos] at same
  have low := trim (Nat.le_add_right _ _) same
  have eq : highBits k (widthAt d m)=highBits x (widthAt d m) := (digit_agree low 2).mp same
  rw [rule.rule _ low,rule.rule x rfl,eq]

theorem before_wide (t : Transfer x a n p d) (r : Wider a d p (m+1) N)
    (odd : Odd y) (lt : y < 2^m)
    (child : (pairAt x a d m y).1=3 ∨ (pairAt x a d m y).2=3) :
    Live x a n p d m y := by
  have parent := r.earlier (Nat.le_succ m)
  obtain ⟨_,s,_,start⟩ := t.parent r.cover r.short
  obtain ⟨_,j,w,_,cap⟩ := Frequency.content_bound start m lt
  have eq := wide_index t parent odd lt
  unfold poly at eq
  rw [w.degree] at eq
  have old : 1 ≤ m := by
    by_contra! bad
    rw [show m=0 by omega,pow_zero] at lt
    obtain ⟨_,h⟩ := odd
    omega
  have first := wide_index t r odd (by rw [pow_succ];omega)
  have last := wide_index t r (odd_right odd old) (by rw [pow_succ];omega)
  have count := Flow.balance x (address t.seed.1 lt)
  rw [← indexAt, Nat.add_assoc d,← plus,← indexAt,← indexAt] at count
  refine ⟨t,odd,lt,?_⟩
  simp only [pairAt] at child
  omega

theorem Live.band_wide (b : Live x a n p d m y) (r : Wider a d p m N) : Band x a n p d m y := by
  induction m generalizing y with
  | zero => have := b.pos;omega
  | succ m ih =>
    by_cases zero : m=0
    · subst m
      have bound := b.bound
      obtain ⟨i,hi⟩ := b.odd
      rw [show y=1 by norm_num at bound;omega]
      exact initial b.root
    obtain ⟨j,lt,odd,side⟩ := previous (by omega : 1 ≤ m) b.odd b.bound
    have child : (pairAt x a d m j).1=3 ∨ (pairAt x a d m j).2=3 := by
      rcases side with h|h
      · exact Or.inl (show indexAt x a d (m+1) j=3 by rw [← h,b.here])
      · exact Or.inr (show indexAt x a d (m+1) (j+2^m)=3 by rw [← h,b.here])
    have band := ih (before_wide b.root r odd lt child) (r.earlier (Nat.le_succ m))
    intro k hk
    have both := band.pair_wide r hk
    refine ⟨b.root.move (trim (width_base d _) hk.symm),b.odd,b.bound,?_⟩
    have here := b.here
    rcases side with h|h
    · rw [h] at here ⊢
      exact (congrArg Prod.fst both).trans here
    · rw [h] at here ⊢
      exact (congrArg Prod.snd both).trans here

end

-- DeepSlope.lean
section
open Stripes.Continue Center Density Frequency Moments Finset
variable {x a n p d m N k y q u v : ℕ}

theorem Live.slope_floor_wide (b : Live k a n p d m y) (r : Wider a d p m N) :
    High (slope k a d N m y) ((baseOrder d p:ℤ)+m) := by
  have both := b.minimum_wide r
  simpa only [Nat.cast_zero,add_zero] using
    (scale_slope b.root r.short b.odd m 0).mp (both.1.sub both.2)

theorem Live.stops_iff_wide (b : Live k a n p d m y) (r : Wider a d p m N) :
    stops k a d p N m y ↔ (test k a d p N m y 1 ↔ test k a d p N m (y+2^m) 1) := by
  have dif := scale_slope b.root r.short b.odd m 1
  rw [Nat.cast_one] at dif
  rw [stops,← dif]
  refine ⟨fun h => replace_high h,fun eq => ?_⟩
  by_cases left : test k a d p N m y 1
  · exact left.sub (eq.mp left)
  have both := b.minimum_wide r
  have l := visible both.1 (by rw [Nat.add_zero,Nat.cast_add,← Nat.cast_one,
    ← Nat.cast_add,← Nat.cast_add];exact left)
  have h := visible both.2 (by rw [Nat.add_zero,Nat.cast_add,← Nat.cast_one,
    ← Nat.cast_add,← Nat.cast_add];exact mt eq.mpr left)
  have same := Run.cancel_equal l (show Exact (-read k a d N (y+2^m)) _ from
    ⟨neg_ne_zero.mpr h.ne,by rw [padicValRat.neg,h.eq]⟩)
  simpa only [sub_eq_add_neg,Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero] using same

end

-- SiblingTest.lean
section
open Stripes.Continue Center Density Frequency Moments Run Reflection Finset
variable {a n p d m N k l x y z q j u v : ℕ}

theorem siblings_wide (left : Live k a n p d (m+1) y)
    (right : Live l a n p d (m+1) (y+2^m)) (pos : 1 ≤ m)
    (same : k%2^(widthAt d m)=l%2^(widthAt d m)) (r : Wider a d p (m+1) N) :
    (stops k a d p N (m+1) y ↔ stops l a d p N (m+1) (y+2^m)) ↔ m=1 := by
  have both := digit_change (left.slope_floor_wide r) (right.slope_floor_wide r)
  rw [stops,stops,← both,show (baseOrder d p:ℤ)+((m+1:ℕ):ℤ)+1=
    (baseOrder d p:ℤ)+m+2 by omega]
  exact sibling_change left.root r.short left.odd pos same

end

-- DeepRoutes.lean
section
open Stripes.Continue Center Density Frequency Moments Run Reflection Finset
variable {a n p d m N k l x y z q j u v : ℕ}

theorem Live.classify_wide (b : Live x a n p d m y) (r : Wider a d p (m+1) N) :
    ∃ u v, Rule x a d m y u v ∧ (stops x a d p N m y ↔ u%2=v%2) := by
  have earlier := r.earlier (Nat.le_succ _)
  have band := b.band_wide earlier
  have min := b.minimum_wide earlier
  obtain ⟨u,hu,left⟩ := lift_word_wide b.root earlier b.pos b.odd min.1
  obtain ⟨v,hv,right⟩ := lift_word_wide b.root earlier b.pos (odd_right b.odd b.pos) min.2
  refine ⟨u,v,⟨hu,hv,?_⟩,?_⟩
  · intro k hk
    obtain ⟨l,h,row⟩ := (band k hk).decision_wide r
    exact decode l h row (left k hk).1 (right k hk).1 (left k hk).2 (right k hk).2
  rw [b.stops_iff_wide earlier,(left x rfl).1,(right x rfl).1]
  omega

theorem Rule.live_wide (rule : Rule x a d m y u v) (r : Wider a d p m N)
    (b : Live x a n p d m y) (different : u%2≠v%2) :
    Live (child x d m u) a n p d (m+1) y ∧
    Live (child x d m v) a n p d (m+1) (y+2^m) := by
  have row := (four_cases rule.small rule.short).2
  rw [ite_eq_right different] at row
  have band := b.band_wide r
  have left := band _ (stays _ _ u)
  have right := band _ (stays _ _ v)
  have bound := b.bound
  have eq := rule.rule _ (stays _ _ u)
  have other := rule.rule _ (stays _ _ v)
  rw [extend,lift_bits _ _ _ rule.small,row.1] at eq
  rw [extend,lift_bits _ _ _ rule.short,row.2.1] at other
  exact ⟨⟨left.root,b.odd,by rw [pow_succ];omega,congrArg Prod.fst eq⟩,
    ⟨right.root,odd_right b.odd b.pos,by rw [pow_succ];omega,congrArg Prod.snd other⟩⟩

theorem two_children_wide (b : Live x a n p d m y) (r : Wider a d p (m+1) N)
    (rule : Rule x a d m y u v) (different : u%2≠v%2) :
    (stops (child x d m u) a d p N (m+1) y ↔
      stops (child x d m v) a d p N (m+1) (y+2^m)) ↔ m=1 := by
  obtain ⟨left,right⟩ := rule.live_wide (r.earlier (Nat.le_succ _)) b different
  exact siblings_wide left right b.pos ((stays _ _ u).trans (stays _ _ v).symm) r

end

-- DeepVerdict.lean
section
open Stripes.Continue Density Frequency Moments Reflection Finset
variable {a n p d m N k l x y z q i j u v e t g w : ℕ}

theorem Live.agree_wide (b : Live x a n p d m y) (r : Wider a d p (m+t) N)
    (same : k%2^(widthAt d (m+t))=x%2^(widthAt d (m+t))) :
    watch k a d m y t=watch x a d m y t := by
  induction t generalizing m y with
  | zero => rfl
  | succ t ih =>
    have here := r.earlier (by omega : m ≤ m+(t+1))
    have step := r.earlier (by omega : m+1 ≤ m+(t+1))
    have le : widthAt d (m+1) ≤ widthAt d (m+(t+1)) := by unfold widthAt;omega
    have both := (b.band_wide here).pair_wide step (trim le same)
    rw [show m+(t+1)=m+1+t by omega] at same r
    rw [watch,watch]
    simp only [both]
    split
    · rename_i left
      exact ih (b.left left) r same
    split
    · rename_i right
      exact ih (b.right right) r same
    rfl

end

-- DeepCountStep.lean
section
open Stripes.Continue Density Frequency Moments Reflection Finset
variable {a n p d m N k l x y z q i j u v e t g w : ℕ}
open scoped Classical

theorem halt_count_wide (b : Live x a n p d m y) (r : Wider a d p (m+1) N)
    (halt : stops x a d p N m y) (t g w : ℕ) :
    total x a d m y (t+1) g w=2*(4^t*g) := by
  obtain ⟨u,v,rule,eq⟩ := b.classify_wide r
  exact rule.stopped b.pos (eq.mp halt) t g w

theorem grow_count_wide (b : Live x a n p d m y) (r : Wider a d p (m+1) N)
    (grow : ¬stops x a d p N m y) :
    ∃ l z, Live l a n p d (m+1) y ∧ Live z a n p d (m+1) (y+2^m) ∧
      l%2^(widthAt d m)=x%2^(widthAt d m) ∧ z%2^(widthAt d m)=x%2^(widthAt d m) ∧
      ((stops l a d p N (m+1) y ↔ stops z a d p N (m+1) (y+2^m)) ↔ m=1) ∧
      ∀ t g w, total x a d m y (t+1) g w=2*(4^t*g)+total l a d (m+1) y t g w+
        total z a d (m+1) (y+2^m) t g w := by
  obtain ⟨u,v,rule,eq⟩ := b.classify_wide r
  have diff := mt eq.mpr grow
  obtain ⟨left,right⟩ := rule.live_wide (r.earlier (Nat.le_succ _)) b diff
  exact ⟨_,_,left,right,stays _ _ _,stays _ _ _,two_children_wide b r rule diff,
    rule.growing b.pos diff⟩

end

-- FourSurvivors.lean
section
open Stripes.Continue Density Frequency Moments Reflection Finset
variable {a n p d m N k l x y z q i j u v e t g w : ℕ}

theorem sustained_wide (b : Live x a n p d m y) (late : 2 ≤ m)
    (r : Wider a d p (m+(t+1)) N) (grow : ¬stops x a d p N m y) (g w : ℕ) :
    6*total x a d m y (t+1) g w+8*g=5*(4^(t+1)*g)+12*w := by
  induction t generalizing x m y with
  | zero =>
    obtain ⟨l,z,_,_,_,_,_,bill⟩ := grow_count_wide b r grow
    rw [bill,empty_count,empty_count]
    ring
  | succ t ih =>
    have now := r.earlier (by omega : m+1 ≤ m+(t+1+1))
    obtain ⟨l,z,left,right,_,_,same,bill⟩ := grow_count_wide b now grow
    have next : Wider a d p (m+1+(t+1)) N := r.earlier (by omega)
    have step := next.earlier (by omega : m+1+1 ≤ m+1+(t+1))
    have diff := mt same.mp (by omega : m≠1)
    rw [bill,pow_succ _ (t+1)]
    by_cases stop : stops l a d p N (m+1) y
    · have more := ih right (by omega) next (fun h => diff (iff_of_true stop h))
      rw [halt_count_wide left step stop]
      rw [pow_succ] at more ⊢
      linarith only [more]
    have fin : stops z a d p N (m+1) (y+2^m) := by
      by_contra miss
      exact diff (iff_of_false stop miss)
    have more := ih left (by omega) next stop
    rw [halt_count_wide right step fin]
    rw [pow_succ] at more ⊢
    linarith only [more]

theorem long_run_wide (tr : Transfer x a n p d) (r : Wider a d p (1+(t+2)) N)
    (first : ¬stops x a d p N 1 1) (second : ¬stops x a d p N 2 1) (g w : ℕ) :
    12*total x a d 1 1 (t+2) g w+32*g=11*(4^(t+2)*g)+48*w := by
  obtain ⟨l,z,left,right,low,_,together,bill⟩ := grow_count_wide (initial tr x rfl)
    (r.earlier (by omega : 2 ≤ 1+(t+2))) first
  have ls := mt (move_second tr r.short (l:=l) low.symm).mp second
  have rs := mt (together.mpr rfl).mpr ls
  have reach : Wider a d p (2+(t+1)) N := r.earlier (by omega)
  have u := sustained_wide left (by decide) reach ls g w
  have v := sustained_wide right (by decide) reach rs g w
  rw [bill,pow_succ _ (t+1)]
  linarith only [u,v]

end

end Stripes.Deep
