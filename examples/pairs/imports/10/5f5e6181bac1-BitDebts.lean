import SixQuestions

namespace DivisorDesk
open Window.Exponents Window.Hundred Window.K

variable {m p x h : ℕ}

/-- Every finite list of queries has some largest allowed divisor h.
    Include zero as well, for trees in which 0 is a legal question. -/
def resolves (m h : ℕ) : Prop :=
  ∀ b c, Observed 16 m b → Observed 16 m c →
    (∀ d, d ≤ h → (d∣b ↔ d∣c)) → b%m=c%m

theorem avoid (prime : p.Prime) (h : ℕ) (u : ℕ) (cop : ¬p∣u) :
    ∃ r, 0<r ∧ (Nat.factorial h).Coprime (p+u*r) := by
  obtain ⟨e,r,out,eq⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (Nat.factorial_pos h).ne' p prime.ne_one
  have clear : ¬p∣p+u*r := by
    intro d
    exact (prime.dvd_mul.mp ((Nat.dvd_add_right (dvd_refl p)).mp d)).elim cop out
  refine ⟨r,Nat.pos_of_ne_zero (fun z => out (z ▸ dvd_zero p)),?_⟩
  rw [eq]
  apply Nat.Coprime.mul_left (Nat.Coprime.pow_left e (prime.coprime_iff_not_dvd.mpr clear))
  exact (Nat.coprime_add_mul_right_right r p u).mpr (prime.coprime_iff_not_dvd.mpr out).symm

/-- One member of the pair may be chosen as the tiny label x. The
    other can pass all observations with the tiny row for x*p. -/
theorem collision (large : 32<m) (low : 0<x) (prime : p.Prime)
    (a : original x) (b : original (x*p)) (div : x∣m) (absent : ¬ x*p∣m)
    (h : ℕ) :
    ∃ y, Observed 16 m x ∧ Observed 16 m y ∧
      x%m=x ∧ y%m=x*p ∧ (∀ d, d≤h → (d∣x ↔ d∣y)) := by
  obtain ⟨u,eq⟩ := div
  have cop : ¬ p ∣ u := by
    intro z
    exact absent (eq ▸ Nat.mul_dvd_mul_left x z)
  obtain ⟨r,_,clear⟩ := avoid prime h u cop
  let y := x*(p+u*r)
  have small : x<m := by unfold original at a;omega
  have high : x*p<m := by unfold original at b;omega
  have step : y%m=x*p := by
    have E : y=x*p+m*r := by unfold y;rw [eq];ring
    rw [E,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt high]
  have tiny := Nat.mod_eq_of_lt small
  refine ⟨y,visible (by rwa [tiny]),visible (by rwa [step]),tiny,step,?_⟩
  intro d bound
  constructor
  · exact fun H => dvd_mul_of_dvd_left H _
  intro pass
  by_cases z : d=0
  · have pos : 0<y := Nat.mul_pos low (Nat.add_pos_left prime.pos _)
    rw [z,zero_dvd_iff] at pass
    omega
  exact (Nat.Coprime.of_dvd_left (Nat.dvd_factorial (Nat.pos_of_ne_zero z) bound)
    clear).dvd_of_dvd_mul_right pass

theorem edge (large : 32<m) (rule : resolves m h) (low : 0<x) (prime : p.Prime)
    (a : original x) (b : original (x*p)) (div : x∣m) : x*p∣m := by
  by_contra gap
  obtain ⟨y,A,B,X,Y,S⟩ := collision large low prime a b div gap h
  have e := rule _ _ A B S
  rw [X,Y] at e
  have := prime.one_lt
  nlinarith

theorem necessary (large : 32<m) (rule : resolves m h) : codeBase ∣ m := by
  have all (p j : ℕ) (pr : p.Prime) (old : original (p^j)) : p^j∣m := by
    induction j with
    | zero => simp
    | succ j ih =>
      have small : original (p^j) := by
        left
        have a : 2 ≤ p := pr.two_le
        rw [pow_succ] at old
        unfold original at old
        have b := Nat.mul_le_mul_left (p^j) a
        omega
      rw [pow_succ] at old ⊢
      exact edge large rule (pow_pos pr.pos _) pr small old (ih small)
  rw [←prices.2.1]
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨p,_,j,_,pr,eq,_,ok,_⟩ := neighbours d hd
  subst d
  exact all _ _ pr (in_tags.mp ok)

end DivisorDesk

namespace DivisorDesk
open Window.Exponents Window.Hundred Window.K

variable {m : ℕ}

def cap : Quiz → ℕ
  | .done _ => 0
  | .ask d y n => max d (max (cap y) (cap n))

theorem within (b : ℕ) (T : Quiz) (d : ℕ) (h : d∈seen b T) : d≤cap T := by
  induction T with
  | done => simp [seen] at h
  | ask e y n u v =>
    rw [seen] at h
    rw [cap]
    rcases Finset.mem_insert.mp h with eq|mem
    · exact eq ▸ le_max_left _ _
    split at mem
    · exact le_trans (u mem) ((le_max_left ..).trans (le_max_right ..))
    · exact le_trans (v mem) ((le_max_right ..).trans (le_max_right ..))

theorem from_tree (T : Quiz) (ok : valid m T) : resolves m (cap T) := by
  intro b c hb hc same
  rw [←ok hb,←ok hc]
  exact same_path T (fun d h => same d (within b T d h))

theorem from_list (S : Finset ℕ) (ok : Fixed m S) : resolves m (S.sup id) :=
  fun _ _ x y h => ok x y fun d e => h d (Finset.le_sup (f:=id) e)

theorem exactly (large : 32<m) (h : Tight m) :
    (∃ k, resolves m k) ↔ codeBase ∣ m := by
  refine ⟨?_,fun e => ⟨_,from_list _ (enough_fixed h e)⟩⟩
  rintro ⟨k,H⟩
  exact necessary large H

theorem cost_tree (large : 32<m) (h : Tight m) (k : ℕ) :
    (∃ T : Quiz, valid m T ∧ depth T ≤ k) ↔ codeBase ∣ m ∧ 6 ≤ k := by
  constructor
  · rintro ⟨T,u,v⟩
    have a := Finset.card_le_card (forced_route large u)
    exact ⟨necessary large (from_tree _ u),
      (show 6=firstSix.card by decide) ▸ a.trans ((path_bound T).trans v)⟩
  · rintro ⟨div,lo⟩
    exact ⟨six,adaptive h div,table.1.le.trans lo⟩

def works (m : ℕ) (xs : List ℕ) :=
  ∀ b c, Observed 16 m b → Observed 16 m c →
    (∀ d ∈ xs, d ∣ b ↔ d ∣ c) → b%m=c%m
theorem as_set (m : ℕ) (xs : List ℕ) : works m xs ↔ Fixed m xs.toFinset := by
  simp only [works,Fixed,labelLaw,List.mem_toFinset]

theorem cost_list (large : 32<m) (h : Tight m) (k : ℕ) :
    (∃ xs : List ℕ, works m xs ∧ xs.length ≤ k) ↔ codeBase ∣ m ∧ 11 ≤ k := by
  constructor
  · rintro ⟨xs,H,v⟩
    have u := (as_set _ _).mp H
    have a := Finset.card_le_card (compulsory large u)
    exact ⟨necessary large (from_list _ u),prices.1.ge.trans (a.trans (xs.toFinset_card_le.trans v))⟩
  · rintro ⟨div,lo⟩
    refine ⟨eleven.toList, (as_set _ _).mpr ?_,?_⟩
    · rw [Finset.toList_toFinset];exact enough_fixed h div
    · rwa [Finset.length_toList,prices.1]

theorem works_set : works ceiling [2,3,4,5,7,8,9,11,13,16,32] := by
  rw [as_set,show [2,3,4,5,7,8,9,11,13,16,32].toFinset=eleven by decide +kernel]
  exact enough_fixed proved prices.2.2

theorem first_possible : (∃ T : Quiz, valid 1441440 T ∧ depth T≤6) :=
  (cost_tree (by decide) stage1 6).mpr ⟨dvd_refl _,le_rfl⟩

theorem least_possible (m : ℕ) (big : 32<m) (ok : ∃ T : Quiz, valid m T) :
    1441440 ≤ m := by
  obtain ⟨T,h⟩ := ok
  exact Nat.le_of_dvd (by omega) (necessary big (from_tree _ h))

theorem no_finite (k : ℕ) : ¬resolves 720720 k := by
  intro h
  exact (by decide : ¬ codeBase ∣ 720720) (necessary (by decide) h)

end DivisorDesk
