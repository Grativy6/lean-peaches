import CloseMail

namespace BeforeMail
open RunNames LineItems BlindTables SecondPeak LostSlip

def Tight : Nat → Row → Row → Prop :=
fun m r t => both (RangeOK lit m r) (both (RangeOK lit m t)
 (both (eqN (Keep lit r) (Keep lit t))
       (Near three (Second m r) (Second m t))))

def SpendLaw : Prop :=
allRows (fun u => allRows (fun v => allN (fun x => allN (fun y => implies (Near three u v) (implies (neN x y)
  (implies (eqN (hits v x) zero) (implies (eqN (hits v y) zero)
   (implies (leN three (Score x y u)) (both (eqN (Score x y u) three)
     (allN (fun z => implies (has z u) (either (eqN z x) (either (eqN z y) (has z v))))))))) )))))

def TipLaw : Prop :=
allN (fun m => allRows (fun t => allN (fun a => implies (ltN zero m) (implies (either (eqN a five) (eqN a (addN five two)))
  (implies (ltN (high t) a) (deny (has (times m a) (Second m t))))))))

def ThirdLaw : Prop :=
allN (fun m => allRows (fun t => allN (fun c => implies (ltN zero m) (implies (leN three c)
  (implies (ltN (high t) (Span c zero))
    (someN (fun x => both (has x (Strip lit m (Span c zero)))
      (both (ltN x (Shelf m c zero)) (deny (has x (Second m t)))))))))))

def MaxLaw : Prop :=
allN (fun m => allRows (fun r => allRows (fun t => implies (Tight m r t) (implies (ltN (high t) (high r))
  (leN (high r) four)))))

theorem spend_law : SpendLaw := by
  intro u v x y h ne xx yy enough
  have up := LostSlip.double_law _ _ _ _ _ ne h
  change x≠y at ne
  change hits v x=0 at xx
  change hits v y=0 at yy
  change 3≤hits u x+hits u y at enough
  change hits u x+hits u y≤hits v x+hits v y+3 at up
  refine ⟨show hits u x+hits u y=3 by omega,?_⟩
  intro z mem
  by_cases a : z=x
  · exact Or.inl a
  right
  by_cases b : z=y
  · exact Or.inl b
  right
  by_cases t : z∈v
  · exact t
  have m : 0<hits u z := List.count_pos_iff.mpr mem
  have n := never t
  obtain ⟨p,q,_,s,g⟩ := h
  have ex := offset g x
  have ey := offset g y
  have ez := offset g z
  have zq : z∈q := List.count_pos_iff.mp (show 0<hits q z by omega)
  have f := List.perm_cons_erase zq
  have lo := f.length_eq
  rw [List.length_cons] at lo
  have eq : ∀ w, z≠w → hits q w=hits (q.erase z) w := by
    intro w d
    unfold hits
    rw [f.count_eq w]
    simp [d]
  have k := two_count (q.erase z) x y ne
  rw [←eq x a,←eq y b] at k
  change q.length≤3 at s
  omega

theorem tip_law : TipLaw := by
  intro m t a hm choice sh mem
  obtain ⟨b,hb,u⟩ := List.mem_flatMap.mp (show m*a∈t.flatMap (Strip true m) from mem)
  obtain ⟨i,p,v⟩ := (value_law _ _ _).mp u
  have e : a=(i+1)*(b-i) := Nat.eq_of_mul_eq_mul_left (show 0<m from hm) v
  have o := upper_mem hb
  change i<b at p
  change high t<a at sh
  change a=5 ∨ a=7 at choice
  rcases (show i+1=1 ∨ i+1=2 ∨ 3≤i+1 by omega) with g|g|g
  · rw [g,Nat.one_mul] at e;omega
  · rw [g,Nat.two_mul] at e;omega
  rcases (show b-i=1 ∨ b-i=2 ∨ 3≤b-i by omega) with k|k|k
  · rw [k,Nat.mul_one] at e;omega
  · rw [k,Nat.mul_two] at e;omega
  have l := Nat.mul_le_mul g k
  omega

theorem third_law : ThirdLaw := by
  intro m t c hm hc sh
  change 0<m at hm
  change 3≤c at hc
  have shape : Span c 0=c+c-1 := rfl
  have defn : Shelf m c 0=m*(c*c)-m := by
    change m*(c*c)-m*1=m*(c*c)-m
    rw [Nat.mul_one]
  by_cases small : c≤4
  · have choice : Span c 0=5 ∨ Span c 0=7 := by omega
    refine ⟨m*Span c 0,foot_law true m _ (show 2≤Span c 0 by omega),?_,
      tip_law m t _ hm choice sh⟩
    have k := Nat.mul_le_mul hc hc
    have b : Span c 0+1<c*c := by omega
    have u := Nat.mul_lt_mul_of_pos_left b hm
    rw [Nat.mul_succ] at u
    change m*Span c 0 < Shelf m c 0
    rw [defn]
    omega
  let x := m*((c-2)*(c+2))
  have e : (c-2)*(c+2)+4=c*c := by
    have k := Nat.mul_le_mul hc hc
    rw [Nat.sub_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm 2 c]
    omega
  refine ⟨x,(value_law _ _ _).mpr ⟨c-3,show c-3<Span c 0 by omega,?_⟩,?_,?_⟩
  · change x=m*((c-3+1)*(Span c 0-(c-3)))
    rw [show c-3+1=c-2 by omega,show Span c 0-(c-3)=c+2 by omega]
  · have f := congrArg (fun v => m*v) e
    change m*((c-2)*(c+2)+4)=m*(c*c) at f
    rw [Nat.mul_add] at f
    change m*((c-2)*(c+2)) < Shelf m c 0
    rw [defn]
    omega
  · intro mem
    obtain ⟨b,hb,v⟩ := List.mem_flatMap.mp (show x∈t.flatMap (Strip true m) from mem)
    have lo : x≤m*(c*(c-1)) := shorter_law m c b x hc (Nat.lt_of_le_of_lt (upper_mem hb) sh) v
    have f : c*(c-1)<(c-2)*(c+2) := by
      have k := Nat.mul_le_mul hc hc
      rw [Nat.mul_sub,Nat.mul_one]
      omega
    exact Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left f hm) lo

theorem max_law : MaxLaw := by
  intro m r t ok sh
  change high t<high r at sh
  change high r≤4
  by_cases p : high r≤4
  · exact p
  have hm : 0<m := ok.1.1
  let c := (high r+1)/2
  let b := high r+1-2*c
  have hc : 3≤c := by unfold c;omega
  have hb : b≤1 := by unfold b c;omega
  have e : high r=Span c b := by unfold Span minus addN one b c;omega
  have ar : Span c b∈r := by
    rw [←e]
    apply largest
    cases r
    · change ¬(0≤4) at p;omega
    · simp
  let H := Crown m c b
  let J := Shelf m c b
  have ne : H≠J := separated hm hc hb
  have j : J≤H := Nat.sub_le _ _
  have miss : ∀ x∈Second m t, x<J := by
    intro x mem
    obtain ⟨a,ha,z⟩ := List.mem_flatMap.mp (show x∈t.flatMap (Strip true m) from mem)
    have lt := Nat.lt_of_le_of_lt (upper_mem ha) (Nat.lt_of_lt_of_eq sh e)
    obtain ⟨l,g⟩ := short_law m c b a _ hm (show 2≤c by omega) hb lt z
    exact Nat.lt_of_le_of_ne l (fun f => Nat.ne_of_gt hc (g f).1)
  have a : hits (Second m t) H=0 := never (fun f => Nat.not_lt_of_le j (miss _ f))
  have k : hits (Second m t) J=0 := never (fun f => Nat.lt_irrefl _ (miss _ f))
  have u : b+1 ≤ hits (Second m r) H :=
    Nat.le_trans (Nat.le_of_eq (Eq.symm (block_law m c b hm (show 2≤c by omega) hb).2.1)) (account ar _)
  have v : 2 ≤ hits (Second m r) J :=
    Nat.le_trans (Nat.le_of_eq (Eq.symm (block_law m c b hm (show 2≤c by omega) hb).2.2)) (account ar _)
  obtain ⟨exactly,noMore⟩ := spend_law _ _ H J ok.2.2.2 ne a k
    (show 3≤hits (Second m r) H+hits (Second m r) J by omega)
  change hits (Second m r) H+hits (Second m r) J=3 at exactly
  have zeroB : b=0 := by omega
  obtain ⟨x,mem,lt,out⟩ := third_law _ t _ hm hc (Nat.lt_of_lt_of_eq sh (e.trans (by rw [zeroB];rfl)))
  have mem2 : x∈Second m r :=
    List.mem_flatMap.mpr ⟨Span c b,ar,by rw [zeroB];exact mem⟩
  have l : x<J := by unfold J;rw [zeroB];exact lt
  rcases noMore x mem2 with f|f|f
  · exact False.elim (Nat.ne_of_lt (Nat.lt_of_lt_of_le l j) f)
  · exact False.elim (Nat.ne_of_lt l f)
  · exact False.elim (out f)

end BeforeMail
