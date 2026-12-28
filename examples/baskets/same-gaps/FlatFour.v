From Stdlib Require Import Arith Bool List ZArith Lia.
Import ListNotations.
Require Import SunflowerGaps OneBend Frames Shelter ThreeOnOne Threshold TwoEdges BoxTurn.
Local Open Scope Z_scope.

Definition V : Spot -> Spot -> Spot -> Zed :=
fun o r x => subZ (Dot (Ydiff o r) (negZ (Xdiff o r)) x) (Dot (Ydiff o r) (negZ (Xdiff o r)) o)
.

Definition Along : Spot -> Spot -> Spot -> Spot -> Prop :=
fun o r s x => either (Segment o r x) (Segment o s x)
.

Definition SumLaw : Prop :=
allP (fun a => allP (fun b => allP (fun c => allP (fun p => allP (fun o => allP (fun r => imp (Diamond a b c p)
 (eqZ (addZ (V o r a) (V o r c)) (addZ (V o r b) (V o r p)))))))))
.

Definition SideLaw : Prop :=
allP (fun o => allP (fun r => allP (fun s => allP (fun x => imp (Arm o s) (imp (Along o r s x)
  (both (imp (leZ zz (V o r s)) (leZ zz (V o r x)))
        (imp (leZ (V o r s) zz) (leZ (V o r x) zz))))))))
.

Definition InjectLaw : Prop :=
allP (fun o => allP (fun r => allP (fun s => allP (fun a => allP (fun b => imp (deny (eqZ (Area o r s) zz))
  (imp (eqZ (V o r a) (V o r b)) (imp (eqZ (V o s a) (V o s b))
   (both (eqZ (xx a) (xx b)) (eqZ (yy a) (yy b))))))))))
.

Definition RigidLaw : Prop :=
allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Diamond a b c p) (imp (deny (eqZ (Area a b c) zz)) (deny (Arms a b c p)))))))
.

Definition FlatLaw : Prop :=
allP (fun a => allP (fun b => allP (fun c => allP (fun p => imp (Diamond a b c p) (imp (deny (eqZ (Area a b c) zz)) (deny (Quad noneN a b c p)))))))
.

Theorem sum_law : SumLaw.
Proof.
  intros a b c p o r [x y].
  unfold eqZ,addZ in x,y. unfold eqZ,V,subZ,Dot,addZ,mulZ.
  assert (x0:xx p=xx a+xx c-xx b)by lia.
  assert (y0:yy p=yy a+yy c-yy b)by lia.
  rewrite x0,y0. unfold Zed. ring.
Qed.

Lemma v_line o r x (h:Segment o r x) : V o r x=0.
Proof. unfold V,subZ. rewrite (proj1 h). lia. Qed.

Lemma view_area o r x : V o r x= -Area o r x.
Proof. unfold V,Area,Dot,Xdiff,Ydiff,negZ,mulZ,addZ,subZ,Zed. ring. Qed.

Theorem side_law : SideLaw.
Proof.
 intros o r s x arm [h|h].
 - rewrite (v_line _ _ _ h). unfold both,imp,leZ,zz. lia.
 - set (u:=Ydiff o r). set (v:=negZ (Xdiff o r)).
   assert (flip:forall a,Dot (-u) (-v) a= -Dot u v a)by (intro a;unfold Dot,addZ,mulZ,Zed;ring).
   change ((0<=Dot u v s-Dot u v o->0<=Dot u v x-Dot u v o) /\
           (Dot u v s-Dot u v o<=0->Dot u v x-Dot u v o<=0)).
   split;intro y.
   + pose proof (half_plane_law o s x u v arm h ltac:(unfold leZ;lia)) as k. unfold leZ in k. lia.
   + pose proof (half_plane_law o s x (-u) (-v) arm h ltac:(unfold leZ;rewrite !flip;lia)) as k.
     unfold leZ in k. rewrite !flip in k. lia.
Qed.

Theorem inject_law : InjectLaw.
Proof.
  intros o r s a b n h g.
  set (u:=yy a-yy b). set (v:=xx b-xx a).
  assert (step:forall p,eqZ (V o p a) (V o p b)->Dot u v o=Dot u v p).
  { intros p e. unfold u,v,Dot,addZ,mulZ. unfold eqZ,V,Dot,Xdiff,Ydiff,negZ,subZ,addZ,mulZ in e. nia. }
  destruct (regular u v o r s (step _ h) (step _ g) n)as [x y].
  unfold u in x. unfold v in y. unfold both,eqZ. lia.
Qed.

Lemma weight o r s a b c p (hr:Arm o r) (hs:Arm o s)
    (ha:Along o r s a) (hb:Along o r s b) (hc:Along o r s c) (hp:Along o r s p)
    (h:Diamond a b c p) (n:Area a b c<>0) : V o r a+V o r c<>0.
Proof.
 intro zero. assert (e:V o r a+V o r c=V o r b+V o r p)by exact (sum_law _ _ _ _ _ _ h).
 assert (vanish:V o r a=0 /\ V o r b=0 /\ V o r c=0).
 { pose proof (side_law _ _ _ _ hs ha)as i. pose proof (side_law _ _ _ _ hs hb)as j.
   pose proof (side_law _ _ _ _ hs hc)as k. pose proof (side_law _ _ _ _ hs hp)as l.
   unfold both,imp,leZ,zz in i,j,k,l. lia. }
 destruct vanish as [i [j k]].
 set (u:=Ydiff o r). set (v:=negZ (Xdiff o r)).
 assert (q:forall z,V o r z=0->Dot u v z=Dot u v o).
 { intros z e0. change (Dot u v z-Dot u v o=0) in e0. lia. }
 destruct (regular u v a b c (eq_trans (q a i) (eq_sym (q b j)))
   (eq_trans (q a i) (eq_sym (q c k))) n)as [x y].
 apply hr. change (Norm u v=0). rewrite x,y. reflexivity.
Qed.

Lemma sums (a b c d i j k l:Z) (x:a+c=b+d) (y:i+k=j+l)
    (u:a+c<>0) (v:i+k<>0)
    (e:a=0 \/ i=0) (f:b=0 \/ j=0) (g:c=0 \/ k=0) (h:d=0 \/ l=0):
    (a=b /\ i=j) \/ (b=c /\ j=k).
Proof. lia. Qed.

Theorem rigid_law : RigidLaw.
Proof.
 intros a b c p dia n [o [r [s [f [g [i [j [k l]]]]]]]].
 pose proof (weight _ _ _ _ _ _ _ f g i j k l dia n)as u.
 assert (flip:forall z,Along o r s z->Along o s r z) by (unfold Along,either;tauto).
 pose proof (weight _ _ _ _ _ _ _ g f (flip _ i) (flip _ j) (flip _ k) (flip _ l) dia n)as v.
 assert (rank:Area o r s<>0).
 { intro h. pose proof (view_area o r s) as z.
   assert (one:forall w,Along o r s w->V o r w=0).
   { intros w p0. pose proof (side_law _ _ _ _ g p0)as step. unfold both,imp,leZ,zz in step. lia. }
   apply u. rewrite (one a i),(one c k). lia. }
 assert (axis:forall z,Along o r s z->V o r z=0 \/ V o s z=0).
 { intros z [h|h];[left|right];now apply v_line. }
 pose proof (sum_law a b c p o r dia)as x.
 pose proof (sum_law a b c p o s dia)as y.
 destruct (sums _ _ _ _ _ _ _ _ x y u v (axis _ i) (axis _ j) (axis _ k) (axis _ l))
    as [[w t]|[w t]].
 - destruct (inject_law o r s a b rank w t)as [h1 h2].
   apply n. unfold eqZ in h1,h2. unfold eqZ,Area,Xdiff,Ydiff,mulZ,subZ,zz.
   rewrite h1,h2. unfold Zed. ring.
 - destruct (inject_law o r s b c rank w t)as [h1 h2].
   apply n. unfold eqZ in h1,h2. unfold eqZ,Area,Xdiff,Ydiff,mulZ,subZ,zz.
   rewrite h1,h2. unfold Zed. ring.
Qed.

Theorem flat_law : FlatLaw.
Proof.
 intros a b c p h n f.
 destruct (zero_law _ _ _ _ f)as [d [hd g]].
 assert (h0:Diamond (Stretch (Z.of_nat d) a) (Stretch (Z.of_nat d) b)
   (Stretch (Z.of_nat d) c) (Stretch (Z.of_nat d) p)).
 { destruct h as [u v]. unfold eqZ,addZ,xx,yy in u,v.
   unfold Diamond,both,eqZ,addZ,Stretch,pt,xx,yy,mulZ. cbn [fst snd].
   split;rewrite <- !Z.mul_add_distr_l;[now rewrite u|now rewrite v]. }
 assert (e:Area (Stretch (Z.of_nat d) a) (Stretch (Z.of_nat d) b) (Stretch (Z.of_nat d) c)=
     Z.of_nat d*Z.of_nat d*Area a b c).
 { unfold Area,Xdiff,Ydiff,Stretch,pt,xx,yy,mulZ,subZ,Zed. cbn [fst snd]. ring. }
 assert (pos:0<Z.of_nat d)by(unfold positive in hd;lia).
 assert (ne:Area (Stretch (Z.of_nat d) a) (Stretch (Z.of_nat d) b) (Stretch (Z.of_nat d) c)<>0).
 { rewrite e. change (Area a b c<>0)in n. intros bad. apply Z.mul_eq_0 in bad. nia. }
 exact (rigid_law _ _ _ _ h0 ne g).
Qed.
