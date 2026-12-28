import RepeatedSwap

namespace ReturnRoad
open PrimeWorkshop.Handle PrimeWorkshop.Column

def fixedList (N : ℕ) (L : List ℕ) (c : ℕ) :=
  ∃ (t : ℕ → ℕ) (d : ℕ → ℕ → ℕ) (R : List ℕ), R.length ≤ c ∧ Entries L t R ∧
    ∀ n p g, target n p ∧ p ∣ g → n-p+1 ≤ N → reading n g (n-p)=1 →
      ∃ i ∈ L, 0 < i ∧ i<n ∧ d (t i) (reading n g i)=p

theorem whole_case (N c : ℕ) (L : List ℕ) : fixedList N L c ↔ flex N L c := by
  constructor
  · rintro ⟨t,d,R,b,v,h⟩
    exact ⟨t,d,R,b,v,fun x => h x.n x.p x.g ⟨x.ok,x.hit⟩⟩
  · rintro ⟨t,d,R,b,v,h⟩
    exact ⟨t,d,R,b,v,fun n p g k => h ⟨n,p,g,k.1,k.2⟩⟩

def choosePlan (N b c : ℕ) :=
  ∃ (f t : ℕ → ℕ) (d : ℕ → ℕ → ℕ) (L R : List ℕ),
    L.length ≤ b ∧ R.length ≤ c ∧ Entries L t R ∧
    ∀ n p g, target n p ∧ p ∣ g → n-p+1 ≤ N → reading n g (n-p)=1 →
      f (n-p+1) ∈ L ∧ 0 < f (n-p+1) ∧ f (n-p+1) < n ∧
        d (t (f (n-p+1))) (reading n g (f (n-p+1)))=p

theorem by_start (N b c : ℕ) : choosePlan N b c ↔ tagged N b c := by
  constructor
  · rintro ⟨f,t,d,L,R,u,v,m,h⟩
    refine ⟨f,t,d,L.toFinset,L.toFinset_card_le.trans u,(countList m).trans v,?_⟩
    intro x cap pre
    obtain ⟨mem,ok⟩ := h x.n x.p x.g ⟨x.ok,x.hit⟩ cap pre
    exact ⟨List.mem_toFinset.mpr mem,ok⟩
  · rintro ⟨f,t,d,L,u,v,h⟩
    refine ⟨f,t,d,L.toList,(L.image t).toList,by rwa [Finset.length_toList],
      by rwa [Finset.length_toList],?_,?_⟩
    · exact fun i m => Finset.mem_toList.mpr
        (Finset.mem_image_of_mem t (Finset.mem_toList.mp m))
    intro n p g k cap pre
    obtain ⟨m,a⟩ := h ⟨n,p,g,k.1,k.2⟩ cap pre
    exact ⟨Finset.mem_toList.mpr m,a⟩

theorem empty_band {p i : ℕ} (pr : p.Prime) (inside : i<2*p-1) (g : ℕ) :
    ¬ p ∣ reading (2*p-1) g i := by
  have c := pr.one_lt
  intro h
  have piece := h.trans (Nat.gcd_dvd_right ..)
  have a := (PrimeWorkshop.Frontier.window pr (show p≤2*p-1 by omega)
    (by omega) inside.le).mp piece
  omega

theorem two_cases :
    reading 12 77 5=11 ∧ reading 12 77 6=77 ∧
    reading 16 77 5=7 ∧ reading 16 77 6=77 := by
  have x := PrimeWorkshop.Handle.square
  simp only [Prod.mk.injEq] at x
  exact ⟨x.2.2.1.2.1,x.2.2.1.2.2,x.2.2.2.2.1,x.2.2.2.2.2⟩

end ReturnRoad

namespace ReturnRoad
open PrimeWorkshop.Handle PrimeWorkshop.Column

def pays (N : ℕ) (L : List ℕ) (c : ℕ) :=
  ∃ (f t : ℕ → ℕ) (d : ℕ → ℕ → ℕ) (R : List ℕ),
    R.length ≤ c ∧ Entries L t R ∧
    ∀ n p g, target n p ∧ p ∣ g → n-p+1 ≤ N → reading n g (n-p)=1 →
      f (n-p+1) ∈ L ∧ 0 < f (n-p+1) ∧ f (n-p+1) < n ∧
        d (t (f (n-p+1))) (reading n g (f (n-p+1)))=p

theorem fixed_ordinary {L : List ℕ} {t f : ℕ → ℕ} {d : ℕ → ℕ → ℕ} {c : ℕ}
    (cap : (L.toFinset.image t).card ≤ c)
    (h : validPlan 23 f L.toFinset (fun i => d (t i))) : pays 23 L c := by
  refine ⟨f,t,d,(L.toFinset.image t).toList,by rwa [Finset.length_toList],?_,?_⟩
  · exact fun i m => Finset.mem_toList.mpr
      (Finset.mem_image_of_mem t (List.mem_toFinset.mpr m))
  intro n p g a bound pre
  obtain ⟨m,ok⟩ := h ⟨n,p,g,a.1,a.2⟩ bound pre
  exact ⟨List.mem_toFinset.mp m,ok⟩

theorem old_set : [1,3,6,12,18,28].toFinset = greedySet := by
  rw [one_swap.1];decide +kernel
theorem new_set : [1,2,6,12,18,28].toFinset = sent 3 := by
  rw [one_swap.2.1];decide +kernel

theorem ready_old : pays 23 [1,3,6,12,18,28] 5 := by
  apply fixed_ordinary (f:=greedy) (t:=mark) (d:=readMark)
  · decide +kernel
  · rw [old_set]; exact greedy_ok

theorem ready_new : pays 23 [1,2,6,12,18,28] 4 := by
  apply fixed_ordinary (f:=chooseColumn 3) (t:=label 3) (d:=decode)
  · decide +kernel
  · rw [new_set]
    intro x bound pre
    have m := ask_mem bound
    exact ⟨Finset.mem_image_of_mem _ m,realizes bound pre ((tables 3 (by decide)).2.2 _ m)⟩

end ReturnRoad
