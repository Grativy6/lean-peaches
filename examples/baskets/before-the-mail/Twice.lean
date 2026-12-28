import WhereFrom

namespace BeforeMail
open RunNames LineItems BlindTables SecondPeak LostSlip

def Tallied : Nat → Row → Prop :=
fun m r => both (RangeOK lit m r) (leN three (total r))

def Close : Nat → Row → Nat → Row → Prop :=
fun m r n t => both (Tallied m r) (both (Tallied n t)
    (Near one (Sheet lit m r) (Sheet lit n t)))

def RowsLaw : Prop :=
allN (fun n => allRows (fun t => allN (fun x => implies (has x (Sheet lit n t)) (divides n x))))

def TwoLaw : Prop :=
allN (fun m => allRows (fun r => allN (fun n => allRows (fun t => implies (Close m r n t) (divides n (times m two))))))

def RatioLaw : Prop :=
allN (fun m => allRows (fun r => allN (fun n => allRows (fun t => implies (Close m r n t) (implies (ltN m n) (eqN n (times m two)))))))

def CarryLaw : Prop :=
allN (fun m => allRows (fun r => allRows (fun t => allN (fun a => implies (Close m r (times m two) t)
  (implies (has a r) (both (Doubled a)
   (allN (fun x => implies (has x (Strip lit m a)) (has x (Sheet lit (times m two) t))))))))))

theorem rows_law : RowsLaw := by
  intro n t x mem
  obtain ⟨a,_,h⟩ := List.mem_flatMap.mp (show x∈t.flatMap (Strip true n) from mem)
  obtain ⟨i,_,e⟩ := (value_law _ _ _).mp h
  exact ⟨(i+1)*(a-i),e⟩

theorem first_pair {m n a : Nat} {t : Row} (lo : 2≤a) :
    n ∣ m*2 ∨ ∃ x, x∈Strip true m a ∧ x∉Sheet true n t := by
  by_cases f : m*a∈Sheet true n t
  · by_cases g : m*(2*(a-1))∈Sheet true n t
    · left
      have h : n ∣ m*a := rows_law _ _ _ f
      have j : n ∣ m*(2*(a-1)) := rows_law _ _ _ g
      rw [Nat.mul_comm 2,← Nat.mul_assoc,Nat.mul_sub,Nat.mul_one] at j
      have p := Nat.dvd_sub (Nat.dvd_mul_left_of_dvd h 2) j
      have x : 2*(m*a)-(m*a-m)*2=m*2 := by
        have u := Nat.mul_le_mul_left m (show 1≤a by omega)
        rw [Nat.mul_one] at u
        omega
      exact x ▸ p
    · exact Or.inr ⟨_,(value_law _ _ _).mpr ⟨1,lo,rfl⟩,g⟩
  · exact Or.inr ⟨_,foot_law true m a lo,f⟩

theorem two_law : TwoLaw := by
  rintro m r n t ⟨⟨ok,big⟩,_,near⟩
  change 3 ≤ r.length at big
  cases r with
  | nil => simp at big
  | cons a r =>
    cases r with
    | nil => simp at big
    | cons b r =>
      rcases first_pair (t:=t) (m:=m) (n:=n) (a:=a) (ok.2 _ (by exact List.mem_cons_self)).1 with d|⟨x,hx,nx⟩
      · exact d
      rcases first_pair (t:=t) (m:=m) (n:=n) (a:=b)
        (ok.2 _ (List.mem_cons_of_mem a List.mem_cons_self)).1 with d|⟨y,hy,ny⟩
      · exact d
      have px : 0<(Strip true m a).count x := List.count_pos_iff.mpr hx
      have py : 0<(Strip true m b).count y := List.count_pos_iff.mpr hy
      by_cases e : x=y
      · subst y
        have v := visit_law _ _ _ x near
        rw [show hits (Sheet lit n t) x=0 from never nx] at v
        change (Strip true m a++(Strip true m b++Sheet true m r)).count x ≤ 1 at v
        simp only [List.count_append] at v
        omega
      · have d := double_law _ _ _ _ _ e near
        rw [show hits (Sheet lit n t) x=0 from never nx,show hits (Sheet lit n t) y=0 from never ny] at d
        have h1 : hits (Strip lit m a) x ≤ hits (Sheet lit m (a::b::r)) x :=
          account List.mem_cons_self _
        have h2 : hits (Strip lit m b) y ≤ hits (Sheet lit m (a::b::r)) y :=
          account (List.mem_cons_of_mem a List.mem_cons_self) _
        unfold leN addN one at d
        change 0<hits (Strip lit m a) x at px
        change 0<hits (Strip lit m b) y at py
        omega

theorem ratio_law : RatioLaw := by
  intro m r n t h lt
  change m<n at lt
  have hm : 0<m := h.1.1.1
  obtain ⟨i,e⟩ := two_law _ _ _ _ h
  change m*2=n*i at e
  change n=m*2
  rcases (show i=0 ∨ i=1 ∨ 2≤i by omega) with g|g|g
  · rw [g,Nat.mul_zero] at e;omega
  · simpa [g] using e.symm
  · have u := Nat.mul_le_mul_left n g
    omega

theorem carry_law : CarryLaw := by
  intro m r t a h mem
  have f : 0<m := h.1.1.1
  have part := h.1.1.2 a mem
  have lo : 2≤a := part.1
  have near : Near 1 (Sheet true m r) (Sheet true (m*2) t) := h.2.2
  have yes : m*a∈Strip true m a := foot_law true m a lo
  have x : 0<hits (Strip true m a) (m*a) := List.count_pos_iff.mpr yes
  have y : hits (Strip true m a) (m*a)≠1 := by
    intro oneHit
    obtain ⟨_,j,e,g⟩ := (center_law _ _ _ _ f part).mp oneHit
    change a=j+j+1 at e
    have p : a=(j+1)*(j+1) := Nat.eq_of_mul_eq_mul_left f g
    rw [Nat.succ_mul,Nat.mul_succ] at p
    have q := Nat.mul_pos (show 0<j by omega) (show 0<j by omega)
    omega
  have z : m*a∈Sheet true (m*2) t := persist near
    (Nat.le_trans (show 2≤hits (Strip true m a) (m*a) by omega) (account mem _))
  obtain ⟨k,eq⟩ := Nat.dvd_of_mul_dvd_mul_left f (show m*2 ∣ m*a from rows_law _ _ _ z)
  rw [Nat.two_mul] at eq
  refine ⟨⟨k,eq⟩,?_⟩
  intro v hv
  have u : 0<hits (Strip lit m a) v := List.count_pos_iff.mpr hv
  rcases reflection_law _ _ _ v part with ⟨j,jh⟩|⟨_,j,jh,_⟩
  · change hits (Strip lit m a) v=j+j at jh
    have p : 2≤hits (Strip true m a) v := by unfold lit at u jh;omega
    exact persist near (Nat.le_trans p (account mem _))
  · change a=j+j+1 at jh
    omega

end BeforeMail
