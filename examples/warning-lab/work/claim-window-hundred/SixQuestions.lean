import ElevenQuestions
noncomputable section
namespace Window.Hundred
open Window.K Window.Warning Window.Exponents Finset

variable {n k d c j N p a b i y t h r m : ℕ}
variable {e u v j' q x z : ℕ}


/-- Each internal node sees only the truth of d dividing the exponent. -/
inductive Quiz where
  | done (r : ℕ)
  | ask (d : ℕ) (yes no : Quiz)
open Quiz

def answer (b : ℕ) : Quiz → ℕ
  | done r => r
  | ask d y n => if d∣b then answer b y else answer b n

def depth : Quiz → ℕ
  | done _ => 0
  | ask _ y n => max (depth y) (depth n)+1

def seen (b : ℕ) : Quiz → Finset ℕ
  | done _ => ∅
  | ask d y n => insert d (if d∣b then seen b y else seen b n)

def valid (m : ℕ) (T : Quiz) :=
  ∀ ⦃b⦄, Observed 16 m b → answer b T=b%m

theorem same_path (T : Quiz) (eq : ∀ d∈seen b T, d∣b ↔ d∣c) :
    answer b T=answer c T := by
  induction T with
  | done => rfl
  | ask d y n iy ih =>
    rw [seen] at eq
    have same := eq d (mem_insert_self ..)
    rw [answer,answer]
    by_cases h : d∣b
    · rw [ite_eq_left h,ite_eq_left (same.mp h)]
      apply iy
      intro q hq
      exact eq q (mem_insert_of_mem (by rwa [ite_eq_left h]))
    · rw [ite_eq_right h,ite_eq_right (mt same.mpr h)]
      apply ih
      intro q hq
      exact eq q (mem_insert_of_mem (by rwa [ite_eq_right h]))

theorem path_bound (T : Quiz) : (seen b T).card ≤ depth T := by
  induction T with
  | done => simp [seen,depth]
  | ask d y n iy ih =>
    rw [seen,depth]
    refine (card_insert_le ..).trans (Nat.succ_le_succ ?_)
    split
    · exact le_max_of_le_left iy
    · exact le_max_of_le_right ih

def firstSix : Finset ℕ := {2,3,5,7,11,13}

theorem forced_route (big : 32<m) {T : Quiz} (ok : valid m T) :
    firstSix ⊆ seen 1 T := by
  intro p hp
  obtain ⟨prime,val⟩ :=
    (show ∀ p∈firstSix, Nat.Prime p ∧ p∈tags by decide +kernel) p hp
  have u := tiny_labels big (by decide : 1∈tags)
  have v := tiny_labels big val
  by_contra miss
  have same : answer 1 T = answer p T := by
    apply same_path
    intro q hq
    rw [Nat.dvd_prime prime,Nat.dvd_one]
    exact (or_iff_left (fun (e : q=p) => miss (e ▸ hq))).symm
  rw [ok u.1,ok v.1,u.2,v.2] at same
  exact prime.ne_one same.symm

def six : Quiz :=
  ask 2
    (ask 4
      (ask 8
        (ask 16 (ask 32 (ask 3 (done 0) (done 32)) (done 16)) (done 8))
        (ask 3 (done 12) (done 4)))
      (ask 3 (done 6) (ask 5 (done 10) (ask 7 (done 14) (done 2)))))
    (ask 3
      (ask 9 (done 9) (ask 5 (done 15) (done 3)))
      (ask 5 (done 5) (ask 7 (done 7) (ask 11 (done 11) (ask 13 (done 13) (done 1))))))

theorem table :
    depth six=6 ∧ ∀ r∈tags, answer r six=r ∧ ∀ d∈seen r six, d∈eleven := by
  decide +kernel

theorem adaptive (good : Tight m) (fits : codeBase∣m) : valid m six := by
  intro b ok
  obtain ⟨hit,all⟩ := table.2 _ (in_tags.mpr (good _ ok))
  refine (same_path (b:=b%m) (c:=b) six ?_).symm.trans hit
  intro d hd
  have div : d∣eleven.lcm id := Finset.dvd_lcm (f:=id) (all d hd)
  rw [prices.2.1] at div
  exact Nat.dvd_mod_iff (div.trans fits)

theorem adaptive_price : IsLeast {z | ∃ T, valid ceiling T ∧ depth T=z} 6 := by
  refine ⟨⟨six,adaptive proved prices.2.2,table.1⟩,?_⟩
  rintro z ⟨T,ok,rfl⟩
  rw [show 6=firstSix.card by decide +kernel]
  exact (card_le_card (forced_route (by decide : 32<ceiling) ok)).trans (path_bound T)

theorem read_one (eq : (∑ j∈range 17,n.choose j)=2^b) :
    answer b six=b%ceiling :=
  adaptive proved prices.2.2 (observed ((Window.Center.standard_count n 16).trans eq) _)

end Window.Hundred
