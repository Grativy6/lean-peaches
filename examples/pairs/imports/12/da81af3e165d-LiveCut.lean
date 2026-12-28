import AllFour

/- Classify every negotiated cut. The same trees can serve several cuts
   when the receiver knows which cut to use at the final decoding stage. -/
namespace Negotiated
open Window.K hiding row
open Window.Live Window.Warning Window.Warning.Lift Finset
set_option maxRecDepth 8192

def route (r i : ℕ) : Fin 2 := if i<r then 0 else 1

def note (r n : ℕ) : Fin 2 :=
  if n≤29 then route r (clock n) else opposite (route r (clock n))

def Works {d : ℕ} (r : ℕ) (p : Fin 2 → Plan d) :=
  ∃ read : Fin 2 → List Bool → ℕ → Prop, ∀ n≥15, ∀ t,
    read (note r n) (record (k:=14) (p (note r n)) n) t ↔ Extra (n+t) 14

def Can (r d : ℕ) := ∃ p : Fin 2 → Plan d, Works r p

theorem check {r d : ℕ} (p : Fin 2 → Plan d) : Works r p ↔
    ∀ c x y, 15≤x → 15≤y → note r x=c → note r y=c →
      record (k:=14) (p c) x=record (k:=14) (p c) y → Same 14 x y := by
  constructor
  · rintro ⟨read,h⟩ c x y a b e f g t
    rw [←h x a,←h y b,e,f,g]
  · intro ok
    refine ⟨fun c w t => ∃ x≥15, note r x=c ∧ record (k:=14) (p c) x=w ∧ Extra (x+t) 14,?_⟩
    intro n hn t
    exact ⟨fun ⟨x,a,e,g,hit⟩ => (ok _ x n a hn e rfl g t).mp hit,
      fun hit => ⟨n,hn,rfl,rfl,hit⟩⟩

theorem late (i : Fin 15) : Trace 14 1 (row i+16) = Trace 14 1 (row i) :=
  (parity_phase (by decide : 0<14) _ _).mpr (Nat.add_mod_right _ _)

theorem first (r : ℕ) (i : Fin 15) : note r (row i)=route r i.val := by
  rw [note,ite_eq_left (by unfold row;omega : row i≤29)]
  congr 1
  unfold clock row
  omega

theorem second (r : ℕ) (i : Fin 15) : note r (row i+16)=opposite (route r i.val) := by
  rw [note,ite_eq_right (by unfold row;omega : ¬row i+16≤29)]
  congr 2
  unfold clock row
  omega

theorem apart {r d : ℕ} {p : Fin 2 → Plan d} (h : Works r p)
    (c : Fin 2) (i j : Fin 15) (hi : route r i.val=c)
    (e : observations (p c) i=observations (p c) j) : i=j := by
  have ok := (check p).mp h
  have a := (first r i).trans hi
  by_cases b : route r j.val=c
  · have same := ok c (row i) (row j) (by unfold row;omega) (by unfold row;omega)
        a ((first r j).trans b) e
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (separate (by decide : 0<14) (by unfold row;omega) (by unfold row;omega)
        (halfway 14) same).elim
    · exact eq
    · have rev : Same 14 (row j) (row i) := fun t => (same t).symm
      exact (separate (by decide : 0<14) (by unfold row;omega) (by unfold row;omega)
        (halfway 14) rev).elim
  have v : note r (row j+16)=c := by
    rw [second]
    have := changed (route r j.val)
    omega
  have eq : record (k:=14) (p c) (row j+16) = observations (p c) j :=
    congrArg (walk (p c)) (late j)
  have same := ok c (row i) (row j+16) (by unfold row;omega) (by unfold row;omega)
      a v (e.trans eq.symm)
  exact (separate (by decide : 0<14) (by unfold row;omega) (by unfold row;omega)
    (halfway 14) same).elim

theorem spare {r d : ℕ} {p : Fin 2 → Plan d} (h : Works r p)
    (c : Fin 2) (S : Finset (Fin 15)) (owns : ∀ i∈S, route r i.val=c) :
    S.card<2*d := by
  have floor := early_floor (show Early d from ⟨note r,p,h⟩)
  have inj : Set.InjOn (observations (p c)) S := fun i hi j _ => apart h c i j (owns i hi)
  have cap := tree_bound (p c) S inj
  by_cases full : S=univ
  · rw [full,card_univ,Fintype.card_fin] at cap ⊢
    omega
  obtain ⟨j,miss⟩ : ∃ j, j∉S := by
    by_contra! all
    exact full (eq_univ_of_forall all)
  have ext : Set.InjOn (observations (p c)) (↑(insert j S : Finset (Fin 15))) := by
    intro x hx y hy e
    rcases mem_insert.mp hx with rfl|a
    · rcases mem_insert.mp hy with rfl|b
      · rfl
      · exact (apart h c _ _ (owns _ b) e.symm).symm
    · exact apart h c _ _ (owns _ a) e
  have more := tree_bound (p c) (insert j S) ext
  rw [card_insert_of_notMem miss] at more
  omega

theorem lower {r d : ℕ} (v : r≤15) (good : Can r d) : r<2*d ∧ 15-r<2*d := by
  obtain ⟨p,h⟩ := good
  let A := fun i : Fin 15 => i.val<r
  have l := spare h 0 (univ.filter A) (fun i hi => ite_eq_left (mem_filter.mp hi).2)
  have u := spare h 1 (univ.filter fun i => ¬A i) (fun i hi => ite_eq_right (mem_filter.mp hi).2)
  have size := card_filter_add_card_filter_not (s:=univ) A
  have eq : (univ.filter A).card=r := by
    have e : (univ.filter A).image Fin.val = range r := by
      ext i
      simp only [mem_image,mem_filter,mem_univ,true_and,mem_range]
      exact ⟨fun ⟨j,a,b⟩ => b ▸ a,fun a => ⟨⟨i,by omega⟩,a,rfl⟩⟩
    rw [←card_image_of_injective _ Fin.val_injective,e,card_range]
  rw [card_univ,Fintype.card_fin] at size
  omega

def sweep : (xs : List ℕ) → ℕ → Plan (xs.length+1)
  | [],z => .ask z .leaf .leaf
  | t::ts,z => .ask t (pad (t+1) (ts.length+1)) (sweep ts z)

def a5 (c : Fin 2) : Plan 5 :=
  if c=0 then sweep [0,14,12,10] 9 else sweep [3,5,7,9] 10
def a6 (c : Fin 2) : Plan 6 :=
  if c=0 then sweep [0,14,12,10,8] 7 else sweep [3,5,7,9,11] 12
def a7 (c : Fin 2) : Plan 7 :=
  if c=0 then sweep [0,14,12,10,8,6] 5 else sweep [3,5,7,9,11,13] 14
def a8 (c : Fin 2) : Plan 8 :=
  if c=0 then sweep [0,14,12,10,8,6,4] 3 else sweep [3,5,7,9,11,13,15] 16

def lamp (i t : ℕ) := if (i+t)%16<2 then 1 else 0

theorem parity (i t : ℕ) : data14 i t=lamp i t := by
  have short : ∀ i : Fin 16, data14 i.val 0=lamp i.val 0 := by decide +kernel
  let j : Fin 16 := ⟨(i+t)%16,by omega⟩
  have reduce : Trace 14 1 (15+(i+t)) = Trace 14 1 (15+j.val) :=
    (parity_phase (by decide : 0<14) _ _).mpr (by
      change (15+(i+t))%16=(15+(i+t)%16)%16
      omega)
  have e := short j
  rw [data_exact] at e ⊢
  calc
    _ = Trace 14 1 (15+(i+t)) 0 := by simp [Trace,Nat.add_assoc]
    _ = lamp j.val 0 := (congrFun reduce 0).trans e
    _ = lamp i t := by simp [lamp,j]

def rank (c : Fin 2) (i : ℕ) := if c=0 then i else 14-i
abbrev Ready {d : ℕ} (p : Fin 2 → Plan d) :=
  ∀ (c : Fin 2) (i : Fin 15) (j : Fin 16), rank c i.val + 1 < 2*d →
    walk (p c) (lamp i.val) = walk (p c) (lamp j.val) → i.val=j.val

set_option maxHeartbeats 2800000 in
theorem ok5 : Ready a5 := by decide +kernel
set_option maxHeartbeats 2800000 in
theorem ok6 : Ready a6 := by decide +kernel
set_option maxHeartbeats 2800000 in
theorem ok7 : Ready a7 := by decide +kernel
set_option maxHeartbeats 2800000 in
theorem ok8 : Ready a8 := by decide +kernel

theorem distinguish {d r x y : ℕ} {p : Fin 2 → Plan d} (ready : Ready p)
    (a : r<2*d) (b : 15-r<2*d) (lo : 15≤x) (le : 15≤y) (now : x≤29)
    (same : note r x=note r y)
    (eq : record (k:=14) (p (note r x)) x = record (k:=14) (p (note r x)) y) : x=y := by
  have q : note r x=route r (clock x) := ite_eq_left now
  have h : clock x<15 := by unfold clock;omega
  have rank_bound : rank (note r x) (clock x)+1<2*d := by
    rw [q]
    unfold route rank
    split_ifs <;> omega
  have e : clock x=clock y := by
    apply ready (note r x) ⟨clock x,h⟩ ⟨clock y,by unfold clock;omega⟩ rank_bound
    have trace (n : ℕ) (hn : 15≤n) : Trace 14 1 n = lamp (clock n) :=
      (clock_exact n hn).trans (funext (parity _))
    rw [record,record,trace x lo,trace y le] at eq
    exact eq
  have near : y≤29 := by
    by_contra far
    have v : note r y=opposite (route r (clock y)) := ite_eq_right far
    rw [q,v,e] at same
    exact changed _ same.symm
  unfold clock at e
  omega

theorem use_pair {d r : ℕ} {p : Fin 2 → Plan d} (ready : Ready p)
    (a : r<2*d) (b : 15-r<2*d) (only : Only 14) : Works r p := by
  apply (check p).mpr
  intro c x y lo le xq yq e
  by_cases live : x≤29
  · rw [←xq] at e
    rw [distinguish ready a b lo le live (xq.trans yq.symm) e]
    exact fun _ => Iff.rfl
  by_cases also : y≤29
  · rw [←yq] at e
    rw [distinguish ready a b le lo also (yq.trans xq.symm) e.symm]
    exact fun _ => Iff.rfl
  intro t
  exact iff_of_false (fun hit => by have := only _ hit;omega)
    (fun hit => by have := only _ hit;omega)

theorem extend {r d D : ℕ} (le : d≤D) (ok : Can r d) : Can r D := by
  induction le with
  | refl => exact ok
  | step _ ih =>
    obtain ⟨p,read,h⟩ := ih
    refine ⟨fun c => .ask 0 (p c) (p c),fun c w => read c w.tail,?_⟩
    intro n hn t
    rw [record,walk]
    split <;> exact h n hn t

theorem sharp (r d : ℕ) (v : r≤15) : Can r d ↔ Only 14 ∧ r<2*d ∧ 15-r<2*d := by
  constructor
  · intro good
    refine ⟨?_,lower v good⟩
    obtain ⟨p,h⟩ := good
    exact early_only (show Early d from ⟨note r,p,h⟩)
  · rintro ⟨only,a,b⟩
    by_cases deep : 8≤d
    · exact extend deep ⟨a8,use_pair ok8 (by omega) (by omega) only⟩
    have sel : d=5 ∨ d=6 ∨ d=7 := by omega
    rcases sel with rfl|rfl|rfl
    · exact ⟨a5,use_pair ok5 a b only⟩
    · exact ⟨a6,use_pair ok6 a b only⟩
    · exact ⟨a7,use_pair ok7 a b only⟩

/- Public labels name cuts, not rows. The two probing trees are common
   to the entire interval. Only the final reader gets the public label. -/
def Shared (l u d : ℕ) (tag : ℕ → ℕ) :=
  ∃ p : Fin 2 → Plan d, ∃ read : ℕ → Fin 2 → List Bool → ℕ → Prop,
    ∀ r, l≤r → r≤u → ∀ n≥15, ∀ t,
    read (tag r) (note r n) (record (k:=14) (p (note r n)) n) t ↔ Extra (n+t) 14

def Names (l u : ℕ) (tag : ℕ → ℕ) :=
  ∀ r s, l≤r → r<s → s≤u → tag r ≠ tag s

theorem split_tag {l u d : ℕ} {tag : ℕ → ℕ} (hu : u≤15)
    (ok : Shared l u d tag) : Names l u tag := by
  obtain ⟨p,read,h⟩ := ok
  intro r s a b c e
  let i : Fin 15 := ⟨r,by omega⟩
  have paid : note r (row i)=note s (row i+16) := by
    rw [first,second]
    change route r r=opposite (route s r)
    simp [route,b,opposite]
  apply separate (by decide : 0<14)
    (show row i < row i+16 by omega) (by unfold row;omega) (halfway 14)
  intro t
  rw [←h r a (by omega) (row i) (by unfold row;omega) t,
    ←h s (by omega) c (row i+16) (by unfold row;omega) t, e, paid, record, record, late]

theorem share {l u d : ℕ} {tag : ℕ → ℕ} {p : Fin 2 → Plan d}
    (answers : ∀ r, l≤r → r≤u → Works r p) (uniq : Names l u tag) : Shared l u d tag := by
  refine ⟨p,fun a c w t => ∃ r, l≤r ∧ r≤u ∧ tag r=a ∧ ∃ x≥15,
      note r x=c ∧ record (k:=14) (p c) x=w ∧ Extra (x+t) 14,?_⟩
  intro r rl ru n hn t
  constructor
  · rintro ⟨s,sl,su,e,x,hx,j,g,hit⟩
    have eq : s=r := by
      rcases lt_trichotomy r s with lt|same|gt
      · exact (uniq r s rl lt su e.symm).elim
      · exact same.symm
      · exact (uniq s r sl gt ru e).elim
    subst s
    exact ((check p).mp (answers r rl ru) _ x n hx hn j rfl g t).mp hit
  · exact fun hit => ⟨r,rl,ru,rfl,n,hn,rfl,rfl,hit⟩

theorem together (l u d : ℕ) (tag : ℕ → ℕ) (lo : l≤u) (hi : u≤15) :
    Shared l u d tag ↔ Only 14 ∧ u<2*d ∧ 15-l<2*d ∧ Names l u tag := by
  constructor
  · intro h
    have client : ∀ r, l≤r → r≤u → Can r d := by
      obtain ⟨p,read,ok⟩ := h
      exact fun r a b => ⟨p,read (tag r),ok r a b⟩
    have a := (sharp l d (by omega)).mp (client l le_rfl lo)
    have b := (sharp u d hi).mp (client u lo le_rfl)
    exact ⟨a.1,b.2.1,a.2.2,split_tag hi h⟩
  · rintro ⟨only,a,b,name⟩
    by_cases deep : 8≤d
    · suffices higher : ∀ D, 8≤D → Shared l u D tag from higher d deep
      intro D h
      induction h with
      | refl => exact share (p:=a8) (fun _ _ _ => use_pair ok8 (by omega) (by omega) only) name
      | step _ ih =>
        obtain ⟨p,read,h⟩ := ih
        refine ⟨fun c => .ask 0 (p c) (p c),fun a c w => read a c w.tail,?_⟩
        intro r rl ru n hn t
        rw [record,walk]
        split <;> exact h r rl ru n hn t
    have sel : d=5 ∨ d=6 ∨ d=7 := by omega
    rcases sel with rfl|rfl|rfl
    · exact share (p:=a5) (fun _ _ _ => use_pair ok5 (by omega) (by omega) only) name
    · exact share (p:=a6) (fun _ _ _ => use_pair ok6 (by omega) (by omega) only) name
    · exact share (p:=a7) (fun _ _ _ => use_pair ok7 (by omega) (by omega) only) name

def possible (l u d m : ℕ) :=
  ∃ tag : ℕ → ℕ, (∀ r, l≤r → r≤u → tag r<m) ∧ Shared l u d tag

theorem tag_price (l u d m : ℕ) (lo : l≤u) (hi : u≤15) :
    possible l u d m ↔ Only 14 ∧ u<2*d ∧ 15-l<2*d ∧ u-l<m := by
  constructor
  · rintro ⟨tag,size,h⟩
    obtain ⟨only,a,b,g⟩ := (together l u d tag lo hi).mp h
    have inj : Set.InjOn (fun n => tag (l+n)) (↑(range (u-l+1))) := by
      intro i il j jl e
      have x := mem_range.mp il
      have y := mem_range.mp jl
      rcases lt_trichotomy i j with lt|same|gt
      · exact (g (l+i) (l+j) (by omega) (by omega) (by omega) e).elim
      · exact same
      · exact (g (l+j) (l+i) (by omega) (by omega) (by omega) e.symm).elim
    have cap := card_le_card_of_injOn (s:=range (u-l+1)) (t:=range m) _ (by
      intro i il
      have := mem_range.mp il
      exact mem_range.mpr (size (l+i) (by omega) (by omega))) inj
    rw [card_range,card_range] at cap
    exact ⟨only,a,b,by omega⟩
  · rintro ⟨only,a,b,cap⟩
    refine ⟨fun r => r-l,fun _ _ _ => by dsimp;omega,(together _ _ _ _ lo hi).mpr ⟨only,a,b,?_⟩⟩
    intro r s rl lt su
    dsimp
    omega

end Negotiated
