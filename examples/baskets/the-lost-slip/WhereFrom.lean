import Labels

namespace LostSlip
open RunNames LineItems BlindTables SecondPeak

def Centered : Bool → Nat → Nat → Nat → Prop :=
fun q m a x => both (eqB q lit) (someN (fun j =>
  both (eqN a (successor (addN j j))) (eqN x (times m (times (successor j) (successor j))))))

def Doubled : Nat → Prop :=
fun v => someN (fun k => eqN v (addN k k))

def Alone : Bool → Nat → Row → Nat → Prop :=
fun q m r x => someN (fun a => someRow (fun s =>
  both (sameBag r (push a s)) (both (Centered q m a x) (eqN (hits (Sheet q m s) x) zero))))

def ReflectionLaw : Prop :=
allB (fun q => allN (fun m => allN (fun a => allN (fun x => implies (SoundPart q m a)
  (either (Doubled (hits (Strip q m a) x)) (Centered q m a x))))))

def PairPriceLaw : Prop :=
allN (fun m => allRows (fun r => allN (fun x => implies (RangeOK off m r) (Doubled (hits (Sheet off m r) x)))))

def CenterLaw : Prop :=
allB (fun q => allN (fun m => allN (fun a => allN (fun x => implies (ltN zero m) (implies (SoundPart q m a)
  (iffP (eqN (hits (Strip q m a) x) one) (Centered q m a x)))))))

def AloneLaw : Prop :=
allB (fun q => allN (fun m => allRows (fun r => allN (fun x => implies (RangeOK q m r)
  (iffP (eqN (hits (Sheet q m r) x) one) (Alone q m r x))))))

def CaseLaw : Prop :=
both (eqN (hits (Sheet off (timesAll (push two (push four blank)))
    (push two (push four blank))) four) four)
  (eqN (hits (Sheet lit one (push two (push two (push three blank)))) four) one)

theorem turn (q : Bool) (m a i j x : Nat) (h : SoundPart q m a)
    (e : i+j+1 = if q then a else a-1) :
    hits (AtIndex q m a i) x = hits (AtIndex q m a j) x := by
  cases q
  · have f : a*(m/a)=m := h.2 rfl
    have sum : (i+1)*(m/a)+(j+1)*(m/a)=m := by
      rw [←Nat.add_mul,show i+1+(j+1)=a by simp at e;omega,f]
    change hits [(i+1)*(m/a),m-(i+1)*(m/a)] x =
      hits [(j+1)*(m/a),m-(j+1)*(m/a)] x
    rw [show m-(i+1)*(m/a)=(j+1)*(m/a) by omega,show m-(j+1)*(m/a)=(i+1)*(m/a) by omega]
    exact (List.Perm.swap _ _ []).count_eq _
  · change hits [m*((i+1)*(a-i))] x=hits [m*((j+1)*(a-j))] x
    simp at e
    rw [show a-i=j+1 by omega,show a-j=i+1 by omega,Nat.mul_comm (i+1)]

theorem block_pairs (q : Bool) (m a x : Nat) (h : SoundPart q m a)
    (n i : Nat) (e : i+i+n=if q then a else a-1) :
    Doubled (hits ((List.range' i n).flatMap (AtIndex q m a)) x) ∨ Centered q m a x := by
  cases n with
  | zero => exact Or.inl ⟨0,rfl⟩
  | succ n =>
    cases n with
    | zero =>
      rw [List.range'_succ,List.flatMap_cons]
      cases q
      · have p : a*(m/a)=m := h.2 rfl
        change i+i+1=a-1 at e
        have s : (i+1)*(m/a)+(i+1)*(m/a)=m := by
          rw [←Nat.add_mul,show i+1+(i+1)=a by omega,p]
        left
        change Doubled (hits [(i+1)*(m/a),m-(i+1)*(m/a)] x)
        rw [show m-(i+1)*(m/a)=(i+1)*(m/a) by omega]
        exact ⟨hits [(i+1)*(m/a)] x,by simp [hits,eqN,addN,List.count_cons]⟩
      · change i+i+1=a at e
        change Doubled (hits [m*((i+1)*(a-i))] x) ∨ Centered true m a x
        rw [show a-i=i+1 by omega]
        by_cases val : x=m*((i+1)*(i+1))
        · exact Or.inr ⟨rfl,i,e.symm,val⟩
        · exact Or.inl ⟨0,never (by simpa using val)⟩
    | succ n =>
      have step := block_pairs q m a x h n (i+1) (by omega)
      rcases step with ⟨k,f⟩|hc
      · left
        rw [List.range'_succ,List.range'_1_concat,List.flatMap_cons,List.flatMap_append,
          List.flatMap_cons,List.flatMap_nil,List.append_nil]
        refine ⟨hits (AtIndex q m a i) x+k,?_⟩
        change hits _ x=k+k at f
        have p := turn q m a i (i+1+n) x h (by omega)
        unfold eqN addN hits
        unfold hits at f p
        simp only [List.count_append]
        omega
      · exact Or.inr hc
termination_by n

theorem reflection_law : ReflectionLaw := by
  intro q m a x h
  unfold Strip emit useAll
  rw [List.range_eq_range']
  exact block_pairs q m a x h _ _ (by cases q <;> simp [choose,minus,one])

theorem pair_price_law : PairPriceLaw := by
  intro m r x ok
  induction r with
  | nil => exact ⟨0,rfl⟩
  | cons a t ih =>
    obtain ⟨k,e⟩ := ih ⟨ok.1,fun i p => ok.2 _ (List.mem_cons_of_mem _ p)⟩
    rcases reflection_law off m a x (ok.2 _ List.mem_cons_self) with ⟨n,f⟩|z
    · refine ⟨n+k,?_⟩
      change (Strip off m a ++ Sheet off m t).count x = n+k+(n+k)
      rw [List.count_append]
      change (Strip off m a).count x=n+n at f
      change (Sheet off m t).count x=k+k at e
      omega
    · exact Bool.noConfusion z.1

theorem center_law : CenterLaw := by
  intro q m a x hm h
  constructor
  · intro e
    rcases reflection_law _ _ _ x h with ⟨n,f⟩|p
    · change hits _ x = 1 at e
      change hits _ x = n+n at f
      omega
    · exact p
  rintro ⟨p,i,e,v⟩
  change q=true at p
  change a=i+i+1 at e
  change x=m*((i+1)*(i+1)) at v
  have l : 2≤a := h.1
  subst q x
  have s : a=Span (i+1) 0 := by unfold Span minus addN one;omega
  rw [s]
  exact (block_law m (i+1) 0 hm (show 2≤i+1 by omega) (Nat.zero_le _)).2.1

theorem alone_law : AloneLaw := by
  intro q m r x ok
  constructor
  · intro occ
    change hits (Sheet q m r) x=1 at occ
    obtain ⟨a,mem,s⟩ := List.mem_flatMap.mp (show x∈r.flatMap (Strip q m) from
      List.count_pos_iff.mp (show 0<hits (Sheet q m r) x by omega))
    have f := List.perm_cons_erase mem
    have e := (List.Perm.flatMap_right (Strip q m) f).count_eq x
    change hits (Sheet q m r) x=(Strip q m a ++ Sheet q m (r.erase a)).count x at e
    rw [List.count_append] at e
    have p : 0<(Strip q m a).count x := List.count_pos_iff.mpr s
    refine ⟨a,_,f,(center_law _ _ _ _ ok.1 (ok.2 a mem)).mp ?_,?_⟩
    · change (Strip q m a).count x=1
      omega
    · change (Sheet q m (r.erase a)).count x=0
      omega
  rintro ⟨a,s,f,p,none⟩
  change r.Perm (a::s) at f
  have oneHit := (center_law q m a x ok.1 (ok.2 _ (f.mem_iff.mpr List.mem_cons_self))).mpr p
  change (Sheet q m r).count x=1
  have e : (Sheet q m r).Perm (Strip q m a++Sheet q m s) := List.Perm.flatMap_right _ f
  rw [e.count_eq x,List.count_append]
  change (Strip q m a).count x=1 at oneHit
  change (Sheet q m s).count x=0 at none
  omega

theorem case_law : CaseLaw := by
  exact ⟨rfl,rfl⟩

end LostSlip
