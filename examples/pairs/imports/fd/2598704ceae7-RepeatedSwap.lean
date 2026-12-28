import AnyRange

namespace ReturnRoad
open PrimeWorkshop.Handle PrimeWorkshop.Column TwoMore

-- The menu is fixed, but this selector may inspect the entire case.
def Entries (L : List ℕ) (t : ℕ → ℕ) (R : List ℕ) := ∀ i ∈ L, t i ∈ R
def flex (N : ℕ) (L : List ℕ) (c : ℕ) : Prop :=
  ∃ (t : ℕ → ℕ) (d : ℕ → ℕ → ℕ) (R : List ℕ), R.length ≤ c ∧ Entries L t R ∧
    ∀ x : Case, ask x ≤ N → clear x → ∃ i ∈ L, good (fun j => d (t j)) x i

theorem countList {L R : List ℕ} {t : ℕ → ℕ} (h : Entries L t R) :
    (L.toFinset.image t).card ≤ R.length := by
  apply le_trans _ R.toFinset_card_le
  apply Finset.card_le_card
  intro a ha
  obtain ⟨i,m,rfl⟩ := Finset.mem_image.mp ha
  exact List.mem_toFinset.mpr (h i (List.mem_toFinset.mp m))

theorem fixed (L : List ℕ) (c : ℕ) : flex 23 L c ↔ canTag L.toFinset c := by
  constructor
  · rintro ⟨t,d,R,cap,h,K⟩
    refine ⟨t,d,(countList h).trans cap,?_⟩
    intro x a b
    obtain ⟨i,m,g⟩ := K x a b
    exact ⟨i,List.mem_toFinset.mpr m,g⟩
  · rintro ⟨t,d,cap,K⟩
    refine ⟨t,d,(L.toFinset.image t).toList,by rwa [Finset.length_toList],?_,?_⟩
    · exact fun i m => Finset.mem_toList.mpr
        (Finset.mem_image_of_mem t (List.mem_toFinset.mpr m))
    intro x a b
    obtain ⟨i,m,g⟩ := K x a b
    exact ⟨i,List.mem_toFinset.mp m,g⟩

def rim : ℕ → ℕ
  | 0 => 4
  | j+1 => start j

def route (a : ℕ) : ℕ → List ℕ
  | 0 => [1,a,6]
  | j+1 => (start (j+1)-1) :: route a j

def absent (N : ℕ) (L : List ℕ) (p : ℕ) :=
  ∃ s, 0<s ∧ s≤N ∧ s<p ∧ p.Prime ∧ ∀ i ∈ L, i<s ∨ p ≤ i

theorem ticket {N p : ℕ} {L R : List ℕ} {t : ℕ → ℕ} {d : ℕ → ℕ → ℕ}
    (tabs : Entries L t R)
    (run : ∀ x : Case, ask x ≤ N → clear x → ∃ i ∈ L, good (fun j => d (t j)) x i)
    (miss : absent N L p) : p ∈ R.map (fun r => d r 1) := by
  obtain ⟨s,lo,cap,lt,pr,out⟩ := miss
  let x := pureCase lo lt pr
  have here : ask x=s := pure_ask ..
  obtain ⟨i,m,a,b,e⟩ := run x (here.le.trans cap) (pure_clear lo lt pr)
  have one : reading x.n x.g i = 1 := by
    apply Nat.Coprime.gcd_eq_one
    apply pr.coprime_iff_not_dvd.mpr
    intro w
    obtain ⟨h,k⟩ := band.mp (show hit x i from ⟨a,b,Nat.dvd_gcd (dvd_refl _) w⟩)
    rw [here] at h
    exact (out i m).elim (not_lt.mpr h) (not_le.mpr k)
  rw [one] at e
  exact List.mem_map.mpr ⟨t i,tabs i m,e⟩

def witness (j a k : ℕ) :=
  ∃ P : List ℕ, P.Nodup ∧ P.length = k ∧
    ∀ p ∈ P, p < start j ∧ absent (rim j) (route a j) p

def supplies (j a k : ℕ) :=
  ∃ (t : ℕ → ℕ) (d : ℕ → ℕ → ℕ) (R : List ℕ), R.length ≤ k ∧ Entries (route a j) t R ∧
    (∀ i ∈ route a j, t i ≤ i ∧ i < start j) ∧
    ∀ x : Case, ask x < start j → clear x → ∃ i ∈ route a j, good (fun r => d (t r)) x i

def sharp (j a k : ℕ) := witness j a k ∧ supplies j a k

theorem cost {j a k N c : ℕ} (r : sharp j a k) (lo : rim j≤N) (hi : N < start j) :
    flex N (route a j) c ↔ k≤c := by
  obtain ⟨⟨P,U,E,A⟩,t,d,R,B,C,_,ok⟩ := r
  constructor
  · rintro ⟨tag,dec,T,sz,tab,run⟩
    have sub : P ⊆ T.map (fun t => dec t 1) := by
      intro p hp
      obtain ⟨s,u,h,w,pr,miss⟩ := (A p hp).2
      exact ticket tab run ⟨s,u,h.trans lo,w,pr,miss⟩
    have bound := U.length_le_of_subset sub
    rw [List.length_map,E] at bound
    exact bound.trans sz
  · exact fun h => ⟨t,d,R,B.trans h,C,fun x le => ok x (le.trans_lt hi)⟩

theorem advance {j a k : ℕ} (r : sharp j a k) : sharp (j+1) a (k+1) := by
  obtain ⟨⟨P,U,E,A⟩,t,d,R,B,C,sites,ok⟩ := r
  let z := start (j+1)-1
  let s := start j
  let q := nxt s
  have s0 : 7 ≤ s := (starts_prime j).1
  have sq : s<q := (after s).1
  have qp : q.Prime := (after s).2
  have qz : q≤z := by
    unfold z
    rw [step]
    exact Nat.le_sub_one_of_lt (after q).1
  have top : start (j+1)=z+1 := by
    unfold z
    have := (starts_prime (j+1)).1
    omega
  have rl : rim j ≤ s := by
    cases j with
    | zero => rw [rim]; exact (by decide : 4 ≤ 7).trans s0
    | succ v => exact (grows.monotone (show 3+v≤3+(v+1) by omega))
  have m : route a (j+1) = z :: route a j := rfl
  constructor
  · refine ⟨q::P,List.nodup_cons.mpr ⟨?_,U⟩,by simp [E],?_⟩
    · exact fun h => (A q h).1.not_ge sq.le
    intro p hp
    rw [m]
    rcases List.mem_cons.mp hp with rfl|hp
    · refine ⟨by omega,s,by omega,le_refl _,sq,qp,?_⟩
      intro i h
      rcases List.mem_cons.mp h with rfl|h
      · exact .inr qz
      · exact .inl (sites i h).2
    obtain ⟨h,st,st0,l,w,pr,miss⟩ := A _ hp
    change p<s at h
    refine ⟨by omega,st,st0,l.trans rl,w,pr,?_⟩
    intro i mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact .inr (by omega)
    · exact miss i mem
  · let tt := fun v => if v=z then z else t v
    let dd := fun v => if v=z then interpret s z else d v
    have low : ∀ i ∈ route a j, t i < z ∧ i < z := by
      intro i hi
      obtain ⟨a,b⟩ := sites _ hi
      change i<s at b
      omega
    rw [supplies,m]
    refine ⟨tt,dd,z::R,by simpa using B,?_,?_,?_⟩
    · intro i mem
      rcases List.mem_cons.mp mem with rfl|mem
      · simp [tt]
      · simp [tt,(low _ mem).2.ne,C _ mem]
    · intro i mem
      rcases List.mem_cons.mp mem with rfl|mem
      · simp [tt,top]
      · simpa [tt,(low _ mem).2.ne] using
          And.intro (sites _ mem).1 ((low _ mem).2.trans (by omega : z<start (j+1)))
    · intro x cap pre
      by_cases early : ask x<s
      · obtain ⟨i,mem,G⟩ := ok x early pre
        refine ⟨i,List.mem_cons_of_mem _ mem,?_⟩
        simpa [good,tt,dd,(low _ mem).2.ne,(low _ mem).1.ne] using G
      · have endpt : z ≤ PrimeWorkshop.Column.limit s := by
          rw [pair_end (by omega : 6 ≤ s)]
          unfold z;rw [step]
        have g := serve (not_lt.mp early) (by omega : ask x ≤ z) endpt pre
        exact ⟨z,by simp,by simpa [good,tt,dd] using g⟩

end ReturnRoad

namespace ReturnRoad
open PrimeWorkshop.Handle PrimeWorkshop.Column

theorem baseOld : sharp 0 3 2 := by
  have seven : start 0=7 := greedy_endpoints.2.2.2.1
  constructor
  · refine ⟨[3,5],by decide,rfl,?_⟩
    rw [seven,rim,route]
    intro p hp
    simp at hp
    rcases hp with rfl|rfl
    · exact ⟨by decide,2,by decide,by decide,by decide,by decide,by decide⟩
    · exact ⟨by decide,4,by decide,by decide,by decide,by decide,by decide⟩
  · rw [supplies,seven,route]
    refine ⟨mark,readMark,[0,6],by decide,by unfold Entries;decide,by decide,?_⟩
    intro x hi pre
    have h := greedy_ok x (show ask x ≤ 23 by omega) pre
    refine ⟨greedy (ask x),?_,h.2⟩
    unfold greedy
    split_ifs <;> simp <;> omega

theorem baseNew : sharp 0 2 1 := by
  have seven : start 0=7 := greedy_endpoints.2.2.2.1
  constructor
  · refine ⟨[5],by decide,rfl,?_⟩
    rw [seven,rim,route]
    intro p hp
    simp at hp
    subst p
    exact ⟨by decide,4,by decide,by decide,by decide,by decide,by decide⟩
  · rw [supplies,seven,route]
    refine ⟨fun _ => 0,fun _ => exceptOne 5,[0],by decide,by unfold Entries;decide,by decide,?_⟩
    intro x hi pre
    exact ⟨send (ask x),by simpa using short (query_first x).1.1 hi,gap_read x pre⟩

theorem recurring (j : ℕ) : sharp j 3 (j+2) ∧ sharp j 2 (j+1) := by
  induction j with
  | zero => exact ⟨baseOld,baseNew⟩
  | succ j ih =>
    exact ⟨advance ih.1,advance ih.2⟩

theorem length_exact (a j : ℕ) : (route a j).length=3+j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [route,List.length_cons,ih];omega

theorem threshold {N j : ℕ} (lo : rim j ≤ N) (hi : N < start j) : lower N = 3+j := by
  have rim_eq : rim j=front (2+j) := by
    cases j with
    | zero => exact greedy_endpoints.2.2.1.symm
    | succ k => rw [rim,start,show 2+(k+1)=3+k by omega]
  rw [rim_eq] at lo
  have a := grows.monotone (show 2≤2+j by omega)
  rw [greedy_endpoints.2.2.1] at a
  have q := (addresses (b:=3+j) (a.trans lo)).mp (visible_price.mpr hi)
  have v : ¬ visible N (2+j) := fun h => (visible_price.mp h).not_ge lo
  rw [addresses (a.trans lo)] at v
  unfold lower;split_ifs <;> omega
end ReturnRoad
