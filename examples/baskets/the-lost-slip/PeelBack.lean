import Ends

namespace LostSlip
open RunNames LineItems BlindTables SecondPeak

def Keep : Bool → Row → Nat :=
fun q r => choose q (minus (total r) (times two (ratio (total r) two))) (timesAll r)

def Contest : Bool → Nat → Row → Row → Prop :=
fun q m r t => both (RangeOK q m r) (both (RangeOK q m t)
  (both (eqN (Keep q r) (Keep q t)) (Near two (Sheet q m r) (Sheet q m t))))

def Ahead : Bool → Nat → Prop :=
fun q m => allRows (fun r => allRows (fun t =>
  implies (Contest q m r t) (deny (ltN (high t) (high r)))))

def ExchangeLaw : Prop :=
allB (fun q => allN (fun m => allRows (fun r => allRows (fun t => implies (Contest q m r t) (Contest q m t r)))))

def SmallerLaw : Prop :=
allB (fun q => allN (fun m => allRows (fun r => allRows (fun t => allRows (fun s => allRows (fun w => allN (fun a => implies (Contest q m r t)
  (implies (sameBag r (push a s)) (implies (sameBag t (push a w))
    (Contest q m s w))))))))))

def TieLaw : Prop :=
allB (fun q => allN (fun m => allRows (fun r => allRows (fun t => implies (Ahead q m)
  (implies (Contest q m r t) (sameBag r t))))))

def LeftLaw : Prop :=
allN (fun m => Ahead off m)

def FirstLaw : Prop :=
allN (fun m => allRows (fun r => allRows (fun t => implies (RangeOK off m r) (implies (RangeOK off m t)
  (implies (eqN (timesAll r) (timesAll t))
    (implies (Near two (Sheet off m r) (Sheet off m t)) (sameBag r t)))))))

theorem exchange_law : ExchangeLaw := by
  rintro q m r t ⟨f,g,e,h⟩
  exact ⟨g,f,Eq.symm e,reverse_law _ _ _ h⟩

theorem product_eq {r t : Row} (h : r.Perm t) : timesAll r=timesAll t := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (fun n => a*n) ih
  | swap a b t => exact Nat.mul_left_comm _ _ _
  | trans _ _ i j => exact i.trans j

theorem retains {q : Bool} {m a : Nat} {r s : Row}
    (h : RangeOK q m r) (p : r.Perm (a::s)) : RangeOK q m s :=
  ⟨h.1,fun x hx => h.2 x (p.mem_iff.mpr (List.mem_cons_of_mem a hx))⟩

theorem smaller_law : SmallerLaw := by
  rintro q m r t s w a ⟨hr,ht,e,h⟩ f g
  change r.Perm (a::s) at f
  change t.Perm (a::w) at g
  have lo : 2≤a := (hr.2 a (f.mem_iff.mpr List.mem_cons_self)).1
  refine ⟨retains hr f,retains ht g,?_,?_⟩
  · cases q
    · change timesAll s=timesAll w
      exact Nat.eq_of_mul_eq_mul_left (show 0<a by omega)
        ((product_eq f).symm.trans (Eq.trans e (product_eq g)))
    · change r.length-2*(r.length/2)=t.length-2*(t.length/2) at e
      rw [f.length_eq,g.length_eq,List.length_cons,List.length_cons] at e
      change s.length-2*(s.length/2)=w.length-2*(w.length/2)
      omega
  · exact drop_law _ _ _ (Strip q m a) _ _
      (List.Perm.flatMap_right _ f) (List.Perm.flatMap_right _ g) h

theorem tied {q : Bool} {m : Nat} (h : Ahead q m) (n : Nat) (r t : Row)
    (bound : r.length≤n) (ok : Contest q m r t) : r.Perm t := by
  have rev := exchange_law _ _ _ _ ok
  have ht : high r = high t := Nat.le_antisymm (Nat.le_of_not_lt (h r t ok))
    (Nat.le_of_not_lt (h t r rev))
  by_cases hr : 0<r.length
  · have ar := largest hr
    have p : 2≤high r := (ok.1.2 _ ar).1
    have at' : high r ∈ t := by
      rw [ht]
      apply largest
      cases t
      · change high r=0 at ht
        omega
      · simp
    have f := List.perm_cons_erase ar
    have g := List.perm_cons_erase at'
    have e := f.length_eq
    rw [List.length_cons] at e
    cases n with
    | zero => omega
    | succ k =>
      have ih := tied h k _ _ (show (r.erase (high r)).length≤k by omega)
        (smaller_law _ _ _ _ _ _ _ ok f g)
      exact f.trans ((ih.cons _).trans g.symm)
  · cases r
    · cases t with
      | nil => exact List.Perm.refl _
      | cons x xs =>
        have p : 2 ≤ x := (ok.2.1.2 x List.mem_cons_self).1
        have a := (maximum (x::xs) 0).mp (Nat.le_of_eq ht.symm) x List.mem_cons_self
        omega
    · simp at hr
termination_by n

theorem tie_law : TieLaw := by
  intro q m r t h
  exact tied h r.length r t (Nat.le_refl _)

theorem inside {m a : Nat} {t : Row} (ok : RangeOK false m t)
    (p : SoundPart false m a) (gt : high t<a)
    (x : Nat) (mem : x ∈ Sheet false m t) :
    m/a < x ∧ x < m-m/a := by
  obtain ⟨b,g,v⟩ := List.mem_flatMap.mp (show x∈t.flatMap (Strip false m) from mem)
  have u := ok.2 b g
  have l : b<a := Nat.lt_of_le_of_lt ((maximum t _).mp (Nat.le_refl _) _ g) gt
  have em : a*(m/a)=m := p.2 rfl
  have pos : 0<m := ok.1
  have hp : 0<m/a := Nat.pos_of_ne_zero (fun e => by rw [e,Nat.mul_zero] at em;omega)
  have sm : m/a < m/b := by
    have e := Nat.mul_lt_mul_of_pos_right l hp
    rw [em] at e
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_eq e (Eq.symm (u.2 rfl)))
  have low : m/b ≤ x := least_law false m b _ u v
  have f := pair_law m b x u v
  have opp : m/b ≤ m-x := least_law false m b _ u f.2
  omega

theorem left_law : LeftLaw := by
  rintro m r t ok gt
  change high t<high r at gt
  have hr : 0<r.length := by cases r <;> simp [high] at * <;> omega
  have h := largest hr
  have p := ok.1.2 _ h
  have lo : 2≤high r := p.1
  by_cases e : high r=2
  · have shape : t=[] := by
      cases t with
      | nil => rfl
      | cons a u =>
        have x : 2≤a := (ok.2.1.2 _ List.mem_cons_self).1
        have y := (maximum (a::u) _).mp (Nat.le_refl _) a List.mem_cons_self
        omega
    have pay : timesAll r = timesAll t := ok.2.2.1
    have prod := product_eq (List.perm_cons_erase h)
    rw [pay,shape] at prod
    change 1=high r*timesAll (r.erase (high r)) at prod
    rw [e,Nat.two_mul] at prod
    omega
  have eq : high r*(m/high r)=m := p.2 rfl
  have hm : 0<m := ok.1.1
  have pos : 0<m/high r := by
    apply Nat.pos_of_ne_zero
    intro hq
    rw [hq,Nat.mul_zero] at eq
    omega
  have ne : m/high r ≠ m-m/high r := by
    have f := Nat.mul_lt_mul_of_pos_right (show 2<high r by omega) pos
    rw [eq,Nat.two_mul] at f
    omega
  have empty1 : hits (Sheet false m t) (m/high r)=0 :=
    never (fun mem => Nat.lt_irrefl _ (inside ok.2.1 p gt _ mem).1)
  have empty2 : hits (Sheet false m t) (m-m/high r)=0 :=
    never (fun mem => Nat.lt_irrefl _ (inside ok.2.1 p gt _ mem).2)
  have d := double_law 2 _ _ _ _ ne ok.2.2.2
  have endpts := ends_law _ _ ok.1 h
  have f := endpts.1
  have g := endpts.2.1
  unfold leN addN ratio two minus off at *
  omega

theorem first_law : FirstLaw := by
  intro m r t l g e h
  exact tie_law _ _ _ _ (left_law _) ⟨l,g,e,h⟩

end LostSlip
