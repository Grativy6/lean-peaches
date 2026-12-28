From Stdlib Require Import Arith Lia Bool List Sorting.Permutation.
Import ListNotations.
Require Import RunNames LineItems BlindTables SecondPeak Overlap Ends PeelBack OddGap Postage TallyBook Labels WhereFrom Twice Shadow Levels OneScale CloseMail RidgeGap SmallCuts Matches Dispatch Stamp.

Definition FoldPart : nat -> nat :=
fun a => choose (atLeast four a) two a
.

Definition Floor : Row -> Row :=
fun s => mapN FoldPart s
.

Definition SwitchBit : bool -> bool -> bool :=
fun x y => orB (andB x (notB y)) (andB (notB x) y)
.

Definition ChooseBase : Sender -> Sender :=
fun f r s => SwitchBit (f r (Floor s)) (oddN (hits s three))
.

Definition UsePlan : Sender -> Sender :=
fun f u v => f (EvenList u) (OddList u v)
.

Definition Tidy : Sender -> Prop :=
fun f => allRows (fun r => allRows (fun s => allRows (fun i1 => allRows (fun i2 => implies (sameBag r i1) (implies (sameBag s i2) (eqB (f r s) (f i1 i2)))))))
.

Definition Alternates : Sender -> Prop :=
fun f => allRows (fun r => allRows (fun s => allRows (fun t => implies (Valid r s) (implies (Valid r t) (implies (StepTo s t) (deny (eqB (f r s) (f r t))))))))
.

Definition Follows : Sender -> Prop :=
fun f => allRows (fun r => allRows (fun s => implies (Valid r s) (eqB (f r s) (ChooseBase f r s))))
.

Definition FolderLaw : Prop :=
allRows (fun r => allRows (fun t => implies (StepTo r t) (sameBag (Floor r) (Floor t))))
.

Definition GivenLaw : Prop :=
allSenders (fun f => implies (Tidy f) (iffP (Protects (UsePlan f)) (Alternates f)))
.

Definition RecipeLaw : Prop :=
allSenders (fun f => implies (Tidy f) (both (Tidy (ChooseBase f)) (Alternates (ChooseBase f))))
.

Definition FreedomLaw : Prop :=
allSenders (fun f => implies (Tidy f) (Protects (UsePlan (ChooseBase f))))
.

Definition FamilyLaw : Prop :=
allSenders (fun f => implies (Tidy f) (iffP (Protects (UsePlan f)) (Follows f)))
.

Lemma map_turn a r t (ok:a=2 \/ a=4) (p:Turn a 3 r t) : sameBag (Floor r) (Floor t).
Proof.
 change (sameBag (a::r) (3::t))in p. pose proof (Permutation_map FoldPart p)as e.
 destruct ok as [-> | ->];apply Permutation_cons_inv with 2;exact e.
Qed.

Theorem folder_law : FolderLaw.
Proof. intros r t [h|h];[exact (map_turn 2 _ _ (or_introl eq_refl) h)|exact (map_turn 4 _ _ (or_intror eq_refl) h)]. Qed.

Lemma naming f (u:Tidy f) r s p q (h:Explains r s p q) : UsePlan f p q=f r s.
Proof. destruct (both_law _ _ _ _ h) as [a b]. exact (u _ _ _ _ a b). Qed.

Lemma infer r s (h:Valid r s) : Explains r s (Side off r s) (Side lit r s).
Proof. split;[exact h|]. split;apply Permutation_refl. Qed.

Lemma replace_even r i j (p:sameBag r i) (h:Valid i j) : Valid r j.
Proof. split;[intros a x;exact (proj1 h a (Permutation_in _ p x))|exact (proj2 h)]. Qed.

Theorem given_law : GivenLaw.
Proof.
 intros f u. split.
 - intros test r s t h g p.
   pose proof (proj1 (change_law _) test _ _ _ _ _ _ _ _ (infer _ _ h)
      (infer _ _ g) (Permutation_refl r) p)as e.
   unfold deny,eqB in e. rewrite (naming _ u _ _ _ _ (infer _ _ h)),(naming _ u _ _ _ _ (infer _ _ g))in e.
   exact e.
 - intro h. apply (proj2 (change_law _)). intros r s i j a b c d x y z p.
   pose proof (h r s j (proj1 x) (replace_even _ _ _ z (proj1 y)) p)as e.
   assert (g:f r j=f i j)by exact (u r j i j z (Permutation_refl _)).
   unfold deny,eqB. rewrite (naming _ u _ _ _ _ x),(naming _ u _ _ _ _ y),<-g. exact e.
Qed.

Lemma toggle (a b c:bool) (p:b<>c) : SwitchBit a b<>SwitchBit a c.
Proof. destruct a,b,c;try congruence;discriminate. Qed.

Theorem recipe_law : RecipeLaw.
Proof.
 intros f h. split.
 - intros r s i j p q.
   assert (g:f r (Floor s)=f i (Floor j))by exact (h _ _ _ _ p (Permutation_map FoldPart q)).
   assert (l:hits s 3=hits j 3)by exact (proj1 (Permutation_count_occ Nat.eq_dec _ _) q _).
   unfold ChooseBase,eqB,three. now rewrite g,l.
 - intros r s t _ _ p.
   assert (e:f r (Floor s)=f r (Floor t))by exact (h _ _ _ _ (Permutation_refl _) (folder_law _ _ p)).
   unfold ChooseBase,deny,eqB. rewrite e.
   apply toggle,opposite. right. exact (eq_sym (one_three _ _ p)).
Qed.

Theorem freedom_law : FreedomLaw.
Proof.
 intros f h. destruct (recipe_law f h)as [p e]. exact (proj2 (given_law _ p) e).
Qed.

Lemma at_place (p u:Row) a (h:a=2 \/ a=4) : StepTo (p++3::u) (p++a::u).
Proof.
 assert (v:Replace a (p++3::u) (p++a::u)).
 { exists (p++u). split;apply Permutation_sym;apply Permutation_middle. }
 pose proof (proj2 (replacement_law a _ _ ltac:(change (a<>3);lia)) v) as k.
 destruct h as [-> | ->];[left|right];exact k.
Qed.

Lemma good_swap (p u r:Row) a b (h:Valid r (p++a::u)) (t:2<=b) : Valid r (p++b::u).
Proof.
 split;[exact (proj1 h)|]. split.
 - intros x hx. apply in_app_iff in hx. destruct hx as [k|[<- | k]];[|exact t|];
     apply (proj1 (proj2 h));unfold has;apply in_app_iff;[now left|right;now right].
 - pose proof (proj2 (proj2 h)) as e. unfold total in *. rewrite length_app in e |- *. exact e.
Qed.

Lemma bit_square (a b c d:bool) (f:a<>b) (g:c<>d) (e:b=d) : a=c.
Proof. destruct a,b,c,d;congruence. Qed.

Lemma walk (r:Row) f g (a:Alternates f) (b:Alternates g) u :
 forall p:Row, Valid r (p++u) -> f r (p++Floor u)=g r (p++Floor u) -> f r (p++u)=g r (p++u).
Proof.
 induction u as [|x u ih];intros p h e;[exact e|].
 assert (lo:2<=x)by (apply (proj1 (proj2 h));unfold has;apply in_app_iff;right;left;reflexivity).
 assert (low:2<=FoldPart x).
 { unfold FoldPart,choose,atLeast,two,four. destruct (x<=?4);lia. }
 pose proof (good_swap _ _ _ _ _ h low) as step.
 assert (folded:f r (p++FoldPart x::u)=g r (p++FoldPart x::u)).
 { specialize (ih (p++[FoldPart x])). rewrite <- !app_assoc in ih. apply ih;[exact step|exact e]. }
 destruct (Nat.le_gt_cases x 4) as [small|big].
 - assert (sm:FoldPart x=2).
   { unfold FoldPart,choose,atLeast,two,four. rewrite (proj2 (Nat.leb_le x 4) small). reflexivity. }
   rewrite sm in folded.
   pose proof (good_swap _ _ _ _ 2 h ltac:(lia))as h2.
   pose proof (good_swap _ _ _ _ 3 h ltac:(lia))as h3.
   pose proof (at_place p u 2 (or_introl eq_refl))as mid.
   pose proof (bit_square _ _ _ _ (a r _ _ h3 h2 mid) (b r _ _ h3 h2 mid) folded)as threeBit.
   assert (x=2 \/ x=3 \/ x=4)by lia. destruct H as [-> | [-> | ->]];[exact folded|exact threeBit|].
   pose proof (at_place p u 4 (or_intror eq_refl))as edge.
   eapply bit_square;[| |exact threeBit];apply not_eq_sym;[apply (a _ _ _ h3 h edge)|apply (b _ _ _ h3 h edge)].
 - assert (eq:FoldPart x=x).
   { unfold FoldPart,choose,atLeast,two,four. rewrite (proj2 (Nat.leb_gt x 4) big). reflexivity. }
   now rewrite eq in folded.
Qed.

Theorem family_law : FamilyLaw.
Proof.
 intros f h. destruct (recipe_law _ h)as [_ g]. split.
 - intros a r s ok. apply (walk r _ _ (proj1 (given_law _ h) a) g s [] ok).
   assert (z:hits (Floor s) 3=0).
   { apply hit_none. unfold Floor,mapN. intro m. apply in_map_iff in m.
     destruct m as [i [k _]]. unfold FoldPart,choose,atLeast,two,four in k.
     destruct (i<=?4)eqn:le;[discriminate|apply Nat.leb_gt in le;lia]. }
   assert (q:Floor (Floor s)=Floor s).
   { unfold Floor,mapN. rewrite map_map. apply map_ext. intro x.
     unfold FoldPart,choose,atLeast,two,four. destruct (x<=?4)eqn:j;[reflexivity|].
     now rewrite j. }
   change (f r (Floor s)=SwitchBit (f r (Floor (Floor s))) (oddN (hits (Floor s) 3))).
   rewrite z,q. destruct (f r (Floor s));reflexivity.
 - intro keep. apply (proj2 (given_law _ h)). intros r s t p q edge.
   unfold deny,eqB. rewrite (keep r s p),(keep r t q). exact (g r s t p q edge).
Qed.
