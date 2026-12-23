import End17
namespace Window.Delay

def menu : List Clock :=
  [⟨1,1⟩,⟨19,18⟩,⟨23,11⟩,⟨29,28⟩,⟨31,5⟩,⟨37,36⟩,⟨41,20⟩,⟨43,14⟩,⟨47,23⟩,
   ⟨53,52⟩,⟨59,58⟩,⟨61,60⟩,⟨67,66⟩,⟨71,35⟩,⟨73,9⟩,⟨79,39⟩,⟨83,82⟩,⟨89,11⟩,
   ⟨97,48⟩,⟨101,100⟩,⟨103,51⟩,⟨107,106⟩,⟨109,36⟩,⟨113,28⟩,⟨127,7⟩,
   ⟨131,130⟩,⟨137,68⟩,⟨139,138⟩]

theorem menu_ok : Checked 17 menu := by decide +kernel

theorem unique_tick {m a b : ℕ} (x : Tick m a) (y : Tick m b) : a=b :=
  Nat.dvd_antisymm (tick_multiple x y.2.1) (tick_multiple y x.2.1)

theorem in_menu {m : Clock} (ok : Valid 17 m) (sm : m.modulus≤142) : m∈menu := by
  have finite : ∀ i : Fin 143, i.val.Coprime (17:ℕ).factorial → i.val ∈ menu.map Clock.modulus := by
    decide +kernel
  obtain ⟨y,a,h⟩ := List.mem_map.mp (finite ⟨m.modulus,Nat.lt_succ_of_le sm⟩ ok.2.2)
  have b := (menu_ok y a).1
  rw [h] at b
  have e := unique_tick b ok.1
  have eq : y=m := by cases y;cases m;congr
  exact eq ▸ a

def shortMenu := menu.filter fun t => t.modulus≤38

theorem useful {a b : Clock} {n : ℕ} (big : 17<n) (d : disagrees 17 n a b=true) :
    a.modulus≤n ∧ b.modulus≤n ∧ a≠b := by
  simp only [disagrees,decide_eq_true_eq] at d
  have l (m : ℕ) (e : n%m≤17) : m≤n :=
    le_of_not_gt (fun h => by rw [Nat.mod_eq_of_lt h] at e;omega)
  exact ⟨l _ d.1,l _ d.2.1,fun h => d.2.2 (by rw [h])⟩

theorem move_pair {cs : List Clock} (len : cs.length=3) (seen : reject 17 38 cs=true) :
    ∃ a b c, cs.Perm [a,b,c] ∧ a.modulus≤38 ∧ b.modulus≤38 := by
  obtain ⟨a,ma,t⟩ := List.any_eq_true.mp seen
  obtain ⟨b,mb,h⟩ := List.any_eq_true.mp t
  obtain ⟨x,y,ne⟩ := useful (by decide) h
  have p := List.perm_cons_erase ma
  have v := List.perm_cons_erase ((List.mem_cons.mp (p.subset mb)).resolve_left ne.symm)
  have u := p.trans (v.cons a)
  obtain ⟨c,e⟩ := List.length_eq_one_iff.mp (show ((cs.erase a).erase b).length=1 from by
    have := u.length_eq
    simp only [List.length_cons] at this
    omega)
  rw [e] at u
  exact ⟨a,b,c,u,x,y⟩

theorem transfer {cs ts : List Clock} {n : ℕ}
    (move : ∀ x∈cs, x.modulus≤n → x∈ts) (big : 17<n)
    (yes : reject 17 n cs=true) : reject 17 n ts=true := by
  obtain ⟨a,ma,f⟩ := List.any_eq_true.mp yes
  obtain ⟨b,mb,good⟩ := List.any_eq_true.mp f
  obtain ⟨l,r,_⟩ := useful big good
  exact List.any_eq_true.mpr ⟨_,move _ ma l,List.any_eq_true.mpr ⟨_,move _ mb r,good⟩⟩

def fits (cs : List Clock) :=
  reject 17 38 cs=true ∧ reject 17 47 cs=true ∧ reject 17 142 cs=true

instance (cs : List Clock) : Decidable (fits cs) := by unfold fits;infer_instance

theorem small_menu :
    ∀ a∈shortMenu, ∀ b∈shortMenu, ∀ c∈menu,
      fits [a,b,c] → List.Perm [a,b,c] three := by decide +kernel

-- One conflicting pair at 38 already limits two of the three moduli.
-- A third modulus above 142 contributes to none of these tests. Replace
-- it by a neutral clock and obtain a contradiction in the finite menu.
theorem forced {cs : List Clock} (len : cs.length=3) (ok : Checked 17 cs)
    (yes : fits cs) : cs.Perm three := by
  obtain ⟨a,b,c,perm,x,y⟩ := move_pair len yes.1
  have sm (z : Clock) (mem : z∈[a,b,c]) (lo : z.modulus≤38) : z∈shortMenu :=
    List.mem_filter.mpr ⟨in_menu (ok _ (perm.symm.subset mem)) (by omega),decide_eq_true lo⟩
  let u : Clock := if c.modulus≤142 then c else ⟨1,1⟩
  have hu : u∈menu := by
    unfold u
    split
    · exact in_menu (ok _ (perm.symm.subset (by simp : c∈[a,b,c]))) (by assumption)
    · decide
  have relay (n : ℕ) (high : 17<n) (low : n≤142) (test : reject 17 n cs=true) :
      reject 17 n [a,b,u]=true := by
    apply transfer _ high test
    intro t mt lt
    have := perm.subset mt
    simp only [List.mem_cons,List.not_mem_nil,or_false] at this
    rcases this with rfl|rfl|rfl
    · simp
    · simp
    · simp [u,lt.trans low]
  have win : fits [a,b,u] := ⟨relay 38 (by decide) (by decide) yes.1,
    relay 47 (by decide) (by decide) yes.2.1,relay 142 (by decide) (by decide) yes.2.2⟩
  have p := small_menu a (sm _ (by simp) x) b (sm _ (by simp) y) u hu win
  have change : u=c := by
    have m : u∈three := p.subset (by simp)
    unfold u at m ⊢
    split
    · rfl
    · rename_i h
      rw [ite_eq_right h] at m
      exact absurd m (by decide)
  rw [change] at p
  exact perm.trans p

theorem all_minimizers {cs : List Clock} (len : cs.length=3) (ok : Checked 17 cs) :
    ask 17 cs=[] ↔ cs.Perm three := by
  have h : ask 17 cs=[] ↔ Handles cs := by
    simp [ask,to_twenty_one.2,List.eq_nil_iff_forall_not_mem,Handles]
  rw [h]
  constructor
  · intro f
    exact forced len ok ⟨f _ (by decide),f _ (by decide),f _ (by decide)⟩
  · intro p n m
    exact transfer (fun _ a _ => p.symm.subset a) (by
      have big : ∀ t∈sampleRows, 17<t := by decide
      exact big _ m) (three_work.2 _ m)

end Window.Delay
