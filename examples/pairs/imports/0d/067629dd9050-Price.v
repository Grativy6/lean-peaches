From Stdlib Require Import List Arith Lia Bool.
Require Import Readers.

Fixpoint pack (n:nat) (f:nat->bool) :=
  match n with
  | 0 => 0
  | S j => Nat.b2n (f 0) + 2 * pack j (fun i=>f (S i))
  end.
Fixpoint mark (z i:nat) :=
  match i with
  | 0 => Nat.odd z
  | S j => mark (Nat.div2 z) j
  end.

Lemma limit n f : pack n f < 2^n.
Proof.
 revert f. induction n as [|n ih]; [cbn; lia|].
 intro f. specialize (ih (fun i=>f (S i))). cbn. destruct (f 0); cbn; lia.
Qed.
Lemma recover n a b : pack n a=pack n b -> forall i,i<n -> a i=b i.
Proof.
 revert a b. induction n as [|n ih]; [intros;lia|].
 intros a b eq i hi. cbn in eq.
 assert (step:pack n (fun i=>a (S i))=pack n (fun i=>b (S i)))
   by (destruct (a 0), (b 0); cbn in eq; lia).
 destruct i as [|i].
 - destruct (a 0), (b 0); cbn in eq; try reflexivity; lia.
 - exact (ih _ _ step i (ltac:(lia))).
Qed.
Lemma unpack n z : z < 2^n -> pack n (mark z)=z.
Proof.
 revert z. induction n as [|n ih]; [cbn; lia|].
 intros z hz. change (Nat.b2n (Nat.odd z) + 2 * pack n (mark (Nat.div2 z))=z).
 pose proof (Nat.div2_odd z). cbn in hz. rewrite ih; lia.
Qed.
Lemma pack_agree n a b : (forall i,i<n -> a i=b i) -> pack n a=pack n b.
Proof.
 revert a b. induction n as [|n ih]; [auto|].
 intros a b h. cbn. rewrite (h 0 (ltac:(lia))).
 rewrite (ih (fun i=>a (S i)) (fun i=>b (S i)) (fun i hi=>h (S i) (ltac:(lia)))).
 reflexivity.
Qed.

Lemma unique_images (k:nat->nat) xs : NoDup xs ->
    (forall i j,In i xs -> In j xs -> k i=k j -> i=j) -> NoDup (map k xs).
Proof.
 intro nd. induction nd as [|x xs abs _ ih]; intro h; cbn; constructor.
 - intros a. apply in_map_iff in a. destruct a as [j [eq mem]].
   assert (e:j=x) by (apply h; cbn; auto). subst. contradiction.
 - apply ih. intros i j u v. apply h; cbn; auto.
Qed.

Lemma slots n m (k:nat->nat) :
   (forall i,i<n -> k i<m) ->
   (forall i j,i<n -> j<n -> k i=k j -> i=j) -> n<=m.
Proof.
 intros ran inj.
 assert (nd:NoDup (map k (seq 0 n))).
 { apply unique_images; [apply seq_NoDup|].
   intros i j u v. apply in_seq in u,v. apply inj; lia. }
 assert (sub:incl (map k (seq 0 n)) (seq 0 m)).
 { intros z u. apply in_map_iff in u. destruct u as [i [<- u]].
   apply in_seq in u. apply in_seq. split; [lia|apply ran; lia]. }
 pose proof (NoDup_incl_length nd sub) as h.
 rewrite length_map, !length_seq in h. exact h.
Qed.

Section Tags.
Variable G : Game.
Definition seats n (slot:world G->nat) (rep:nat->world G) :=
  (forall x,active G x -> slot x<n) /\
  (forall i,i<n -> active G (rep i) /\ slot (rep i)=i) /\
  (forall x y,edge G x y -> slot x=slot y) /\
  forall x,active G x -> path G (rep (slot x)) x.
Definition advance m :=
  exists k:code G->nat,(forall b,sufficient G b -> k b<m) /\ routed G (sufficient G) k.
Definition later (quiet:bool) m :=
  exists (k:code G->world G->nat) (d:nat->decoder G),
    forall b,sufficient G b ->
    (quiet=true -> forall x y,path G x y -> k b x=k b y) /\
    forall x,k b x<m /\ forall o,d (k b x) o (see G x o) (b x) <-> ask G x o=true.

Definition blocks n (group slot:world G->nat) (rep:nat->nat->world G) big :=
  (forall x,active G x -> slot x<n) /\
  (forall i,i<n -> active G (rep big i) /\ group (rep big i)=big /\ slot (rep big i)=i) /\
  (forall x y,edge G x y -> group x=group y /\ slot x=slot y) /\
  forall x,active G x -> path G (rep (group x) (slot x)) x.
Definition keyed (group:world G->nat) m :=
  exists (k:code G->nat->nat) (d:nat->decoder G),
    (forall b,sufficient G b -> forall i,k b i<m) /\
    forall b,sufficient G b -> forall x o,d (k b (group x)) o (see G x o) (b x) <-> ask G x o=true.

Lemma grouped_iff r (hr:sufficient G r) n group slot rep big (H:blocks n group slot rep big) m :
    keyed group m <-> 2^n<=m.
Proof.
 destruct H as [ran [seat [step connected]]]. split.
 - intros [k [d [bound good]]].
   assert (lockstep:forall b c,sufficient G b -> sufficient G c -> forall x,active G x ->
             k b (group x)=k c (group x) -> b x=c x).
   { intros b c hb hc x [y edge] eq.
     pose proof (proj1 (proper_iff G _) hc x y edge) as ne.
     pose proof (proj1 (step _ _ edge)) as xy.
     destruct edge as [o [t no]].
     assert (ne':b x<>c y).
     { intro same. pose proof (good b hb x o) as u. pose proof (good c hc y o) as v.
       rewrite eq,xy,t,same in u. destruct (ask G x o),(ask G y o); intuition discriminate. }
     destruct (b x), (c x), (c y); congruence. }
   pose (flip:=fun z x=>xorb (r x) (mark z (slot x))).
   assert (ok:forall z,sufficient G (flip z)).
   { intros z. apply proper_iff. intros x y h.
     pose proof (proj1 (proper_iff G _) hr x y h) as ne.
     unfold flip. rewrite (proj2 (step x y h)).
     destruct (r x), (r y), (mark z (slot y)); cbn; congruence. }
   apply (slots _ _ (fun z=>k (flip z) big)); [intros; apply bound; auto|].
   intros i j u v eq. rewrite <- (unpack n i u), <- (unpack n j v). apply pack_agree.
   intros l hl. destruct (seat l hl) as [a [g b]].
   pose proof (lockstep _ _ (ok i) (ok j) _ a) as e. rewrite g in e.
   specialize (e eq). unfold flip in e. rewrite b in e.
   destruct (r (rep big l)), (mark i l), (mark j l); cbn in e; congruence.
 - intro room. pose (k:=fun (b:code G) a=>pack n (fun i=>b (rep a i))).
   exists k,(fun i o t m=>exists c y,sufficient G c /\ k c (group y)=i /\
                           see G y o=t /\ c y=m /\ ask G y o=true).
   split.
   + intros b _ a. eapply Nat.lt_le_trans; [apply limit|assumption].
   + intros b hb x o. split.
     * intros [c [y [hc [eq [u [v p]]]]]]. destruct (ask G x o) eqn:q; [auto|].
       assert (e:edge G y x) by (exists o;split;congruence).
       assert (a:active G x) by (exists y;apply reverse;auto).
       rewrite (proj1 (step y x e)) in eq. unfold k in eq.
       pose proof (recover _ _ _ eq (slot x) (ran x a)) as same. cbn in same.
       pose proof (proj1 (mask_iff G r hr c) hc _ _ (connected x a)) as t.
       rewrite same, (proj1 (mask_iff G r hr b) hb _ _ (connected x a)) in t.
       exfalso. apply (proj1 (proper_iff _ _) hc y x e).
       destruct (r x), (b x), (c x); cbn in t; congruence.
     * intro h. exists b,x; auto.
Qed.

Lemma advance_iff r (hr:sufficient G r) n slot rep (H:seats n slot rep) m :
    advance m <-> 2^n<=m.
Proof.
 destruct H as [ran [seat [step path]]].
 assert (h:blocks n (fun _=>0) slot (fun _=>rep) 0).
 { split; [auto|]. split.
   - intros i hi. destruct (seat i hi); auto.
   - split; [intros; split; auto|auto]. }
 rewrite <- (grouped_iff r hr _ _ _ _ _ h m). split.
 - intros [k [lim [d u]]]. exists (fun b _=>k b),d. split; [auto|exact u].
 - intros [k [d [lim u]]]. exists (fun b=>k b 0). split; [auto|exists d;exact u].
Qed.

Lemma later_iff r (hr:sufficient G r) x (cx:active G x) quiet m : later quiet m <-> 2<=m.
Proof.
 destruct cx as [y e]. split.
 - intros [k [d h]]. pose (neg:=fun u=>negb (r u)).
   assert (hn:sufficient G neg).
   { apply proper_iff. intros u v a. pose proof (proj1 (proper_iff _ _) hr u v a).
     unfold neg. destruct (r u), (r v); cbn; congruence. }
   destruct (proj2 (h _ hr) x) as [i p]. destruct (proj2 (h _ hn) y) as [j q].
   pose proof (proj1 (proper_iff G _) hr x y e) as ne.
   assert (same:r x=neg y) by (unfold neg; destruct (r x), (r y); cbn; congruence).
   destruct e as [o [a b]]. specialize (p o). specialize (q o).
   assert (diff:k r x <> k neg y).
   { intro eq. rewrite eq,a,same in p. destruct (ask G x o),(ask G y o); intuition discriminate. }
   lia.
 - intros room. destruct hr as [d u].
   exists (fun b x=>Nat.b2n (xorb (r x) (b x))),
     (fun i o t m=>d o t (xorb (Nat.eqb i 1) m)).
   intros b hb. split.
   + intros _ x' y' c. rewrite (proj1 (mask_iff G r (ex_intro _ d u) b) hb _ _ c). reflexivity.
   + intro z. split.
     * destruct (xorb (r z) (b z)); cbn; lia.
     * intro o. specialize (u z o). destruct (r z), (b z); exact u.
Qed.
End Tags.
