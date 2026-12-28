From Stdlib Require Import Arith Bool List ZArith Lia.
Import ListNotations.

Definition Zed := Z.
Definition Spot := (Z*Z)%type.
Definition Field := list Spot.
Definition Mask := Spot -> bool.
Definition allN (p:nat->Prop) := forall i,p i.
Definition allZ (p:Zed->Prop) := forall i,p i.
Definition allP (p:Spot->Prop) := forall i,p i.
Definition allS (p:Field->Prop) := forall i,p i.
Definition allM (p:Mask->Prop) := forall i,p i.
Definition someZ (p:Zed->Prop) := exists i,p i.
Definition someP (p:Spot->Prop) := exists i,p i.
Definition both (p q:Prop) := p /\ q.
Definition either (p q:Prop) := p \/ q.
Definition imp (p q:Prop) := p -> q.
Definition iffP (p q:Prop) := p <-> q.
Definition deny (p:Prop) := ~p.
Definition same (p q:nat) := p=q.
Definition below (p q:nat) := p<=q.
Definition plus (p q:nat) := p+q.
Definition cut (p q:nat) := p-q.
Definition eqZ (p q:Zed) := p=q.
Definition addZ (p q:Zed) := (p+q)%Z.
Definition subZ (p q:Zed) := (p-q)%Z.
Definition mulZ (p q:Zed) := (p*q)%Z.
Definition mag (v:Zed) := Z.abs v.
Definition sizeZ (v:Zed) := Z.abs_nat v.
Definition castZ (n:nat) := Z.of_nat n.
Definition zz := 0%Z.
Definition smaller (x y:Zed) := Z.leb x y.
Definition disk (x y r:nat) := let a:=Z.of_nat x in let b:=Z.of_nat y in let z:=Z.of_nat r in
  Z.leb (a*a+b*b) (z*z).
Definition pairLe (x y a b:nat) := Z.leb (Z.of_nat x * Z.of_nat x + Z.of_nat y * Z.of_nat y)
  (Z.of_nat a * Z.of_nat a + Z.of_nat b * Z.of_nat b).
Definition yes (x:bool) := x=true.
Definition andB (x y:bool) := x && y.
Definition eqb (x y:nat) := Nat.eqb x y.
Definition leb (x y:nat) := Nat.leb x y.
Definition xx (p:Spot) := fst p.
Definition yy (p:Spot) := snd p.
Definition member (l:Field) (p:Spot) := In p l.
Definition every (l:Field) (m:Mask) := forallb m l.
Definition lengthOf (l:Field) := length l.
Definition hits (l:Field) (m:Mask) := length (filter m l).
Definition verdict (b c:bool) : nat := if b then (if c then 3 else 1) else (if c then 2 else 0).
Definition tri (l:Field) (p:Spot->Spot->Spot->Prop) :=
  forall a, In a l -> forall b, In b l -> forall c, In c l -> p a b c.
Fixpoint afterOne (m:Spot->Spot->bool) (k:nat) (l:Field) : bool :=
  match l with [] => true | b::r => Nat.leb (hits r (m b)) k && afterOne m k r end.
Fixpoint afterTwo (m:Spot->Spot->Spot->bool) (k:nat) (l:Field) : bool :=
  match l with [] => true | a::r => afterOne (m a) k r && afterTwo m k r end.
Definition origin : Spot := (0%Z,0%Z).
Definition solo (p:Spot) : Field := [p].
Definition duet (p q:Spot) : Field := [p;q].
Definition bare : Field := [].
Definition yesN : nat := 1.
Definition two : nat := 2.
Definition noneN : nat := 0.

Definition Admits : Mask -> Field -> Prop :=
fun m l => yes (every l m)
.

Definition Only : Mask -> Mask -> Field -> Prop :=
fun m s l => both (Admits m l) (deny (Admits s l))
.

Definition Answer : Mask -> Mask -> Field -> nat :=
fun m s l => verdict (every l m) (every l s)
.

Definition Disjoint : Mask -> Mask -> Prop :=
fun m s => allP (fun p => imp (yes (m p)) (deny (yes (s p))))
.

Definition Separable : Mask -> Mask -> Prop :=
fun m s => allS (fun l => imp (deny (same (lengthOf l) noneN))
  (deny (both (Admits m l) (Admits s l))))
.

Definition Lens : nat -> nat -> nat -> Mask :=
fun r a e p => disk (plus a (cut (sizeZ (xx p)) e)) (cut (sizeZ (yy p)) e) r
.

Definition Seam : nat -> nat -> Mask :=
fun a e p => andB (leb (sizeZ (xx p)) (plus a e)) (leb (sizeZ (yy p)) e)
.

Definition ClosedBy : nat -> nat -> nat -> Mask :=
fun r a d p => andB (Seam a noneN p) (pairLe (sizeZ (xx p)) r d a)
.

Definition Nested : Mask -> Mask -> Prop :=
fun s m => allP (fun p => imp (yes (s p)) (yes (m p)))
.

Definition Xdiff : Spot -> Spot -> Zed :=
fun a b => subZ (xx b) (xx a)
.

Definition Ydiff : Spot -> Spot -> Zed :=
fun a b => subZ (yy b) (yy a)
.

Definition Area : Spot -> Spot -> Spot -> Zed :=
fun a b c => subZ (mulZ (Xdiff a b) (Ydiff a c)) (mulZ (Ydiff a b) (Xdiff a c))
.

Definition Room : Spot -> Spot -> Spot -> Zed :=
fun a b c => addZ (addZ (mag (Xdiff a b)) (mag (Xdiff a c)))
  (addZ (mag (Ydiff a b)) (mag (Ydiff a c)))
.

Definition Near : nat -> Spot -> Spot -> Spot -> bool :=
fun w a b c => smaller (mag (Area a b c)) (mulZ (castZ w) (Room a b c))
.

Definition Norm : Zed -> Zed -> Zed :=
fun u v => addZ (mag u) (mag v)
.

Definition Proper : Zed -> Zed -> Prop :=
fun u v => deny (eqZ (Norm u v) zz)
.

Definition Dot : Zed -> Zed -> Spot -> Zed :=
fun u v p => addZ (mulZ u (xx p)) (mulZ v (yy p))
.

Definition Band : nat -> Zed -> Zed -> Zed -> Mask :=
fun w u v h p => smaller (mag (subZ (addZ (Dot u v p) (Dot u v p)) h))
  (mulZ (castZ w) (Norm u v))
.

Definition AnyLine : Field -> Prop :=
fun l => someZ (fun u => someZ (fun v => someZ (fun h =>
  both (Proper u v) (Admits (Band noneN u v h) l))))
.

Definition Flat : Field -> Prop :=
fun l => tri l (fun a b c => eqZ (Area a b c) zz)
.

Definition Breaks : Field -> Prop :=
fun l => someP (fun a => someP (fun b => someP (fun c =>
  both (member l a) (both (member l b) (both (member l c) (deny (eqZ (Area a b c) zz)))))))
.

Definition Scan : nat -> nat -> Field -> bool :=
fun w k l => afterTwo (Near w) k l
.

Definition Ceiling : nat -> Field -> nat -> Prop :=
fun w l n => allZ (fun u => allZ (fun v => allZ (fun h =>
  imp (Proper u v) (below (hits l (Band w u v h)) n))))
.

Definition Attains : nat -> Field -> nat -> Prop :=
fun w l n => someZ (fun u => someZ (fun v => someZ (fun h =>
  both (Proper u v) (same (hits l (Band w u v h)) n))))
.

Definition CanExplain : nat -> Field -> nat -> Prop :=
fun w l f => someZ (fun u => someZ (fun v => someZ (fun h =>
  both (Proper u v) (below (lengthOf l) (plus (hits l (Band w u v h)) f)))))
.

Definition SupportLaw : Prop :=
allM (fun m => allS (fun l => 
  iffP (Admits m l) (allP (fun p => imp (member l p) (yes (m p))))))
.

Definition MeetingLaw : Prop :=
allM (fun m => allM (fun s => allS (fun l => 
  iffP (same (Answer m s l) yesN) (Only m s l))))
.

Definition SplittingLaw : Prop :=
allM (fun m => allM (fun s => allS (fun l => 
  iffP (same (Answer m s l) two) (Only s m l))))
.

Definition TiedLaw : Prop :=
allM (fun m => allM (fun s => allS (fun l => 
  iffP (same (Answer m s l) (plus yesN two)) (both (Admits m l) (Admits s l)))))
.

Definition OutsideLaw : Prop :=
allM (fun m => allM (fun s => allS (fun l => 
  iffP (same (Answer m s l) noneN) (both (deny (Admits m l)) (deny (Admits s l))))))
.

Definition SilenceLaw : Prop :=
allM (fun m => allM (fun s => 
  same (Answer m s bare) (plus yesN two)))
.

Definition UniversalLaw : Prop :=
allM (fun m => allM (fun s => 
  iffP (Separable m s) (Disjoint m s)))
.

Definition CenterLaw : Prop :=
allN (fun r => allN (fun a => allN (fun e => 
  imp (below a r) (same (Answer (Lens r a e) (Seam a e) (solo origin)) (plus yesN two)))))
.

Definition HalfLaw : Prop :=
allN (fun r => allN (fun a => allN (fun e => 
  iffP (Nested (Seam a e) (Lens r a e)) (below (plus a a) r))))
.

Definition NoSplitOnlyLaw : Prop :=
allN (fun r => allN (fun a => allN (fun e => 
  iffP (allS (fun l => deny (Only (Seam a e) (Lens r a e) l))) (below (plus a a) r))))
.

Definition PinchLaw : Prop :=
allN (fun r => allN (fun a => allN (fun d => 
  iffP (someP (fun p => yes (ClosedBy r a d p))) (yes (pairLe noneN r d a)))))
.

Definition CompleteLaw : Prop :=
allN (fun r => allN (fun a => allP (fun p => 
  iffP (yes (ClosedBy r a r p)) (yes (Seam a noneN p)))))
.

Definition StripLaw : Prop :=
allN (fun w => allZ (fun u => allZ (fun v => allZ (fun h => allP (fun p => allP (fun q => allP (fun z => 
  imp (Proper u v) (imp (yes (Band w u v h p)) (imp (yes (Band w u v h q))
    (imp (yes (Band w u v h z)) (yes (Near w p q z))))))))))))
.

Definition LineLaw : Prop :=
allS (fun l => 
  iffP (AnyLine l) (Flat l))
.

Definition TriangleLaw : Prop :=
allS (fun l => 
  iffP (deny (AnyLine l)) (Breaks l))
.

Definition TwoLaw : Prop :=
allP (fun p => allP (fun q => 
  AnyLine (duet p q)))
.

Definition UnframedLaw : Prop :=
allM (fun m => allS (fun l => 
  iffP (both (Admits m l) (deny (AnyLine l))) (both (Admits m l) (Breaks l))))
.

Definition BoundLaw : Prop :=
allN (fun w => allN (fun n => allS (fun l => 
  imp (yes (Scan w n l)) (Ceiling w l (plus n two)))))
.

Definition ThresholdLaw : Prop :=
allN (fun w => allS (fun l => allN (fun n => allN (fun f => 
  imp (Ceiling w l n) (imp (Attains w l n)
    (iffP (CanExplain w l f) (below (lengthOf l) (plus n f))))))))
.

Theorem support_law : SupportLaw.
Proof. intros m l. exact (forallb_forall _ _). Qed.

Theorem meeting_law : MeetingLaw.
Proof.
  intros m s l. unfold Answer, iffP, same, noneN, yesN, two, plus, Only, both, deny, Admits, yes.
  destruct (every l m), (every l s); cbn; intuition congruence.
Qed.

Theorem splitting_law : SplittingLaw.
Proof.
  intros m s l. unfold Answer, iffP, same, noneN, yesN, two, plus, Only, both, deny, Admits, yes.
  destruct (every l m), (every l s); cbn; intuition congruence.
Qed.

Theorem tied_law : TiedLaw.
Proof.
  intros m s l. unfold Answer, iffP, same, noneN, yesN, two, plus, both, Admits, yes.
  destruct (every l m), (every l s); cbn; intuition congruence.
Qed.

Theorem outside_law : OutsideLaw.
Proof.
  intros m s l. unfold Answer, iffP, same, noneN, yesN, two, plus, both, deny, Admits, yes.
  destruct (every l m), (every l s); cbn; intuition congruence.
Qed.

Theorem silence_law : SilenceLaw.
Proof. intros m s. reflexivity. Qed.

Lemma one_point (m:Mask) (p:Spot) : Admits m (solo p) <-> yes (m p).
Proof. unfold Admits, yes, every, solo. cbn. now rewrite andb_true_r. Qed.

Theorem universal_law : UniversalLaw.
Proof.
  intros m s. split.
  - intros h p hm hs. apply (h (solo p)). discriminate.
    exact (conj (proj2 (one_point _ _) hm) (proj2 (one_point _ _) hs)).
  - intros h [|p l] hn [hm hs]. apply hn. reflexivity.
    apply (h p). apply (proj1 (support_law _ _) hm). now left.
    apply (proj1 (support_law _ _) hs). now left.
Qed.

Theorem center_law : CenterLaw.
Proof.
  intros r a e h. apply (proj2 (tied_law _ _ _)).
  unfold both. rewrite !one_point. split.
  - change (disk (a+(0-e)) (0-e) r = true). unfold disk.
    apply Z.leb_le. unfold below in h. nia.
  - change (((0 <=? a+e) && (0 <=? e)) = true). reflexivity.
Qed.

Theorem half_law : HalfLaw.
Proof.
  intros r a e. split.
  - intro h.
    pose (p := (Z.of_nat (a+e),0%Z) : Spot).
    assert (hx : sizeZ (xx p) = a+e).
    { unfold p,sizeZ,xx. cbn [fst]. rewrite Zabs2Nat.id. reflexivity. }
    assert (hy : sizeZ (yy p) = 0) by reflexivity.
    assert (hs : yes (Seam a e p)).
    { unfold yes, Seam, andB, leb, plus. rewrite hx,hy. apply andb_true_iff. split; apply Nat.leb_le; lia. }
    specialize (h p hs).
    unfold yes,Lens,plus,cut,disk in h. rewrite hx,hy in h.
    apply Z.leb_le in h. unfold below,plus. nia.
  - intros h p hs. unfold yes,Seam,andB,leb,plus in hs.
    apply andb_true_iff in hs as [hx hy]. apply Nat.leb_le in hx,hy.
    unfold below,plus in h. unfold yes,Lens,plus,cut,disk. apply Z.leb_le. nia.
Qed.

Theorem no_split_only_law : NoSplitOnlyLaw.
Proof.
  intros r a e. split.
  - intro h. apply (proj1 (half_law r a e)). intros p hs.
    destruct (Lens r a e p) eqn:hm. reflexivity.
    exfalso. apply (h (solo p)). split.
    + apply one_point. exact hs.
    + intro h0. apply one_point in h0. unfold yes in h0. congruence.
  - intros h l [hs hm]. apply hm. apply (proj2 (support_law _ _)).
    intros p hp. apply (proj2 (half_law _ _ _) h).
    exact (proj1 (support_law _ _) hs p hp).
Qed.

Theorem pinch_law : PinchLaw.
Proof.
  intros r a d. split.
  - intros [p h]. unfold yes,ClosedBy,andB in h.
    apply andb_true_iff in h as [_ ht].
    unfold pairLe in ht. apply Z.leb_le in ht.
    unfold yes,pairLe,noneN. apply Z.leb_le. nia.
  - intro h. exists origin. unfold yes,ClosedBy,andB.
    apply andb_true_iff. split. reflexivity. exact h.
Qed.

Theorem complete_law : CompleteLaw.
Proof.
  intros r a p. unfold yes,ClosedBy,andB,iffP. rewrite andb_true_iff.
  split. exact (@proj1 _ _).
  intro h. split. exact h. unfold Seam, andB, leb, plus, noneN in h.
  apply andb_true_iff in h as [hx _]. apply Nat.leb_le in hx.
  unfold pairLe. apply Z.leb_le. nia.
Qed.

Lemma shift (w:nat) (u v h:Zed) (p q:Spot) :
    yes (Band w u v h p) -> yes (Band w u v h q) ->
    (Z.abs (Dot u v q - Dot u v p) <= Z.of_nat w * Norm u v)%Z.
Proof.
  unfold yes,Band,smaller,mag,subZ,addZ,mulZ,castZ.
  intros hp hq. apply Z.leb_le, Z.abs_le in hp,hq. apply Z.abs_le. lia.
Qed.

Lemma component (a b k x y:Z) :
  (Z.abs a <= k)%Z -> (Z.abs b <= k)%Z ->
  (Z.abs (a*x-b*y) <= k*(Z.abs x+Z.abs y))%Z.
Proof.
  intros ha hb.
  pose proof (Z.abs_triangle (a*x) (-(b*y))) as t.
  rewrite Z.abs_opp, !Z.abs_mul in t.
  pose proof (Z.abs_nonneg x). pose proof (Z.abs_nonneg y). nia.
Qed.

Theorem strip_law : StripLaw.
Proof.
  intros w u v h p q z good hp hq hz.
  pose proof (shift w u v h p q hp hq) as h1.
  pose proof (shift w u v h p z hp hz) as h2.
  assert (hu : (u * Area p q z =
    (Dot u v q - Dot u v p)*Ydiff p z - (Dot u v z - Dot u v p)*Ydiff p q)%Z).
  { unfold Area,Xdiff,Ydiff,Dot,subZ,mulZ,addZ. ring. }
  assert (hv : (v * Area p q z =
    (Dot u v z - Dot u v p)*Xdiff p q - (Dot u v q - Dot u v p)*Xdiff p z)%Z).
  { unfold Area,Xdiff,Ydiff,Dot,subZ,mulZ,addZ. ring. }
  pose proof (component _ _ _ (Ydiff p z) (Ydiff p q) h1 h2) as bu.
  pose proof (component _ _ _ (Xdiff p q) (Xdiff p z) h2 h1) as bv.
  rewrite <-hu, Z.abs_mul in bu. rewrite <-hv, Z.abs_mul in bv.
  assert (pos : (0 < Norm u v)%Z).
  { unfold Proper,deny,eqZ,zz,Norm,addZ,mag in good. unfold Norm,addZ,mag.
    pose proof (Z.abs_nonneg u). pose proof (Z.abs_nonneg v). lia. }
  unfold yes,Near,smaller,mulZ,castZ,Room,mag,addZ. apply Z.leb_le.
  apply (proj2 (Z.mul_le_mono_pos_l _ _ _ pos)).
  rewrite Z.mul_assoc, (Z.mul_comm (Norm u v) (Z.of_nat w)).
  rewrite (Z.mul_add_distr_l (Z.of_nat w * Norm u v)).
  replace (Norm u v * Z.abs (Area p q z))%Z with
    (Z.abs u * Z.abs (Area p q z) + Z.abs v * Z.abs (Area p q z))%Z by
    (unfold Norm,mag,addZ; ring).
  rewrite (Z.add_comm (Z.abs (Ydiff p z)) (Z.abs (Ydiff p q))) in bu.
  lia.
Qed.

Lemma unit_line (u v:Zed) (p a:Spot) :
    yes (Band noneN u v (Dot u v a + Dot u v a)%Z p) <-> Dot u v p = Dot u v a.
Proof.
  unfold yes,Band,noneN,smaller,mulZ,castZ,mag,subZ,addZ.
  rewrite Z.leb_le,Z.abs_le. lia.
Qed.

Lemma through (a b p:Spot) :
    eqZ (Area a b p) zz ->
    Dot (Ydiff a b) (-Xdiff a b)%Z p = Dot (Ydiff a b) (-Xdiff a b)%Z a.
Proof.
  unfold eqZ,Area,zz,Dot,Xdiff,Ydiff,subZ,addZ,mulZ. intro d. nia.
Qed.

Lemma usable (a b:Spot) (h:a<>b) : Proper (Ydiff a b) (-Xdiff a b)%Z.
Proof.
  destruct a as [x y]. destruct b as [s t].
  unfold Proper,deny,eqZ,Norm,mag,Xdiff,Ydiff,xx,yy,subZ,zz,addZ. cbn [fst snd].
  intro e. apply h. f_equal; lia.
Qed.

Lemma find_or_all (l:Field) (P:Spot->Prop) (d:forall p, {P p}+{~ P p}) :
  (exists p, In p l /\ P p) \/ (forall p, In p l -> ~ P p).
Proof.
  destruct (Exists_dec P l d) as [h|h].
  - left. now apply Exists_exists.
  - right. intros p hp h0. apply h. apply Exists_exists. now exists p.
Qed.

Theorem line_law : LineLaw.
Proof.
  intro l. split.
  - intros [u [v [h [g ok]]]] a ha b hb c hc.
    pose proof (proj1 (support_law _ _) ok) as p.
    pose proof (strip_law _ _ _ _ _ _ _ g (p a ha) (p b hb) (p c hc)) as result.
    unfold yes,Near,smaller,mag,mulZ,castZ,noneN in result.
    apply Z.leb_le, Z.abs_le in result. unfold eqZ,zz. lia.
  - intro flat. destruct l as [|a l].
    + exists 1%Z,0%Z,0%Z. split. discriminate. reflexivity.
    + assert (diff: forall p:Spot, {p<>a}+{~p<>a}).
      { intro p. assert (test:{p=a}+{p<>a}) by (decide equality; apply Z.eq_dec).
        destruct test. right. congruence. now left. }
      destruct (find_or_all (a::l) (fun p => p<>a) diff) as [[b [hb hn]]|only].
      * exists (Ydiff a b),(- Xdiff a b)%Z.
        pose (z:=Dot (Ydiff a b) (-Xdiff a b)%Z a).
        exists (z+z)%Z. split.
        -- apply usable. congruence.
        -- apply (proj2 (support_law _ _)). intros p hp.
           apply unit_line. apply through. exact (flat a (or_introl eq_refl) b hb p hp).
      * pose (z:=Dot 1%Z 0%Z a).
        exists 1%Z,0%Z,(z+z)%Z. split. discriminate.
        apply (proj2 (support_law _ _)). intros p hp.
        apply unit_line. destruct (diff p) as [h|h].
        -- exfalso. exact (only p hp h).
        -- assert (test:{p=a}+{p<>a}) by (decide equality; apply Z.eq_dec).
           destruct test. now subst. contradiction.
Qed.

Theorem triangle_law : TriangleLaw.
Proof.
  intro l. split.
  - intro absent.
    assert (neq: forall p q z:Spot,
        {Area p q z <> 0%Z}+{~ Area p q z <> 0%Z}).
    { intros. destruct (Z.eq_dec (Area p q z) 0). right. congruence. now left. }
    pose (inner:=fun p q => Exists (fun z => Area p q z<>0%Z) l).
    pose (outer:=fun p => Exists (inner p) l).
    destruct (Exists_dec outer l
       (fun p => Exists_dec (inner p) l
         (fun q => Exists_dec (fun z => Area p q z<>0%Z) l (neq p q)))) as [ha|ha].
    + apply Exists_exists in ha as [a [ia hb]].
      apply Exists_exists in hb as [b [ib hc]].
      apply Exists_exists in hc as [c [ic e]].
      exists a,b,c. exact (conj ia (conj ib (conj ic e))).
    + exfalso. apply absent. apply (proj2 (line_law l)).
      intros a ia b ib c ic. destruct (Z.eq_dec (Area a b c) 0) as [he|he].
      * exact he.
      * exfalso. apply ha. apply Exists_exists. exists a. split. exact ia.
        apply Exists_exists. exists b. split. exact ib. apply Exists_exists. now exists c.
  - intros [a [b [c [ha [hb [hc h]]]]]] sameLine.
    exact (h (proj1 (line_law l) sameLine a ha b hb c hc)).
Qed.

Theorem two_law : TwoLaw.
Proof.
  intros p q. apply (proj2 (line_law _)).
  intros a [ha|[ha|ha]] b [hb|[hb|hb]] c [hc|[hc|hc]]; try contradiction;
    subst; unfold eqZ,Area,Xdiff,Ydiff,zz,subZ,mulZ,Zed; nia.
Qed.

Theorem unframed_law : UnframedLaw.
Proof.
  intros m l. unfold iffP,both. rewrite (triangle_law l). reflexivity.
Qed.

Lemma count_mono (p q:Mask) (l:Field) (h:forall z,p z=true -> q z=true) :
  hits l p<=hits l q.
Proof.
  unfold hits. induction l as [|b r ih]. reflexivity.
  cbn [filter]. destruct (p b) eqn:e.
  - rewrite (h b e). simpl. lia.
  - destruct (q b); simpl; lia.
Qed.

Lemma lead (w k:nat) (l:Field) (m:Mask) (a:Spot)
  (cover:forall b z, m b=true -> m z=true -> Near w a b z=true)
  (test:afterOne (Near w a) k l=true) : hits l m <= k+1.
Proof.
  induction l as [|b r ih]. exact (Nat.le_0_l _).
  cbn [afterOne] in test. apply andb_true_iff in test as [he ht].
  apply Nat.leb_le in he. unfold hits. cbn [filter]. destruct (m b) eqn:e.
  - pose proof (count_mono m (Near w a b) r (fun z => cover b z e)) as step.
    unfold hits in step,he. simpl. lia.
  - exact (ih ht).
Qed.

Theorem bound_law : BoundLaw.
Proof.
  intros w n l test u v h g. unfold yes,Scan in test.
  induction l as [|a r ih]. exact (Nat.le_0_l _).
  cbn [afterTwo] in test. apply andb_true_iff in test as [ht hr].
  unfold below,hits,plus,two. cbn [filter]. destruct (Band w u v h a) eqn:e.
  - pose proof (lead w n r (Band w u v h) a
      (fun b z => strip_law w u v h a b z g e) ht) as step.
    unfold hits in step. simpl. lia.
  - exact (ih hr).
Qed.

Theorem threshold_law : ThresholdLaw.
Proof.
  intros w l n f cap tight. split.
  - intros [u [v [h [g le]]]].
    pose proof (cap u v h g) as b. unfold below,plus in *. lia.
  - intro le. destruct tight as [u [v [h [g e]]]].
    exists u,v,h. split. exact g. unfold same in e. now rewrite e.
Qed.
