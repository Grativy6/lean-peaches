import TallyBook

namespace LostSlip
open RunNames LineItems BlindTables SecondPeak

def Fewer : Nat → Row → Row → Prop :=
fun k u w => someRow (fun p => both (leN (total p) k)
   (sameBag u (unite w p)))

def Unclear : Nat → Prop :=
fun k => someN (fun a => someN (fun b =>
  someRow (fun u => someRow (fun v => someRow (fun w => someRow (fun t =>
   someRow (fun p => someRow (fun q =>
    both (leN (addN a b) k)
      (both (Possible u v) (both (Possible w t)
        (both (deny (ExactMail u v w t))
          (both (Fewer a u p) (both (Fewer a w p)
            (both (Fewer b v q) (Fewer b t q)))))))))))))))

def CommonLaw : Prop :=
allN (fun k => allRows (fun u => allRows (fun w => allRows (fun p => implies (Fewer k u p) (implies (Fewer k w p) (Near k u w))))))

def StampedLaw : Prop :=
allN (fun k => iffP (Unclear k) (leN three k))

def WithoutLaw : Prop :=
both (RangeOK lit one Wings)
  (both (RangeOK lit one (push two Wings))
    (both (Near two (Sheet lit one Wings) (Sheet lit one (push two Wings)))
       (deny (sameBag Wings (push two Wings)))))

theorem common_law : CommonLaw := by
  rintro k u w p ⟨a,la,x⟩ ⟨b,lb,y⟩
  change u.Perm (p++a) at x
  change w.Perm (p++b) at y
  refine ⟨b,a,lb,la,List.perm_iff_count.mpr ?_⟩
  intro z
  simp only [unite,List.count_append,x.count_eq z,y.count_eq z]
  omega

theorem stamped_law : StampedLaw := by
  intro k
  change Unclear k ↔ 3≤k
  constructor
  · rintro ⟨a,b,u,v,w,t,p,q,h,f,g,ne,i,j,l,m⟩
    have s : ¬ a+b≤2 := fun ab => ne (distance_law _ _ _ _ f g
      ⟨a,b,ab,common_law _ _ _ _ i j,common_law _ _ _ _ l m⟩)
    change a+b≤k at h
    omega
  intro h
  obtain ⟨f,g,ne,_⟩ := witness_law
  exact ⟨0,3,blank,SixTwos,blank,NewPeak,blank,Stem,h,f,g,ne,
    ⟨[],Nat.le_refl _,List.Perm.refl _⟩,⟨[],Nat.le_refl _,List.Perm.refl _⟩,
    ⟨[2,2],show 2≤3 by decide,List.Perm.refl _⟩,
    ⟨[3,4,3],Nat.le_refl _,List.Perm.refl _⟩⟩

theorem without_law : WithoutLaw := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [RangeOK,SoundPart,lit,off,one,Wings,push,two,blank,
      ltN,allN,implies,both,has,leN,eqB,zero]
  · simp [RangeOK,SoundPart,lit,off,one,Wings,push,two,blank,
      ltN,allN,implies,both,has,leN,eqB,zero]
  · exact ⟨[2,2],[],Nat.le_refl _,Nat.zero_le _,List.Perm.refl _⟩
  · exact fun e => (by decide : Wings.length ≠ (push two Wings).length) (List.Perm.length_eq e)

end LostSlip
