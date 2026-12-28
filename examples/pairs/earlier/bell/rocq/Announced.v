From Stdlib Require Import Arith Lia Bool List.
Require Import Bell Covers Runs Transport Embed Fold Odd.
Import ListNotations.

Definition support n (xs:list nat):=NoDup xs /\ forall j, In j xs -> j<n.
Definition locates n s xs q :=
 exists t, height t<=q /\ forall i,In i xs -> forall j, In j xs ->
   logAt n (card s i) t=logAt n (card s j) t -> i=j.
Definition side s i j:=phase (card s j) i=?1.
Definition total s xs i:=length (filter (side s i) xs).
Lemma change s i j : i<>j -> side s i j=side s (S i) j.
Proof.
 intro H. unfold side,phase,card. cbn [bit cut].
 destruct (Nat.ltb_spec i (S j)),(Nat.ltb_spec (S i) (S j));[auto|lia|lia|auto].
Qed.
Lemma slow xs s i : NoDup xs ->
 total s xs i <= total s xs (S i)+1 /\ total s xs (S i)<=total s xs i+1.
Proof.
 unfold total. induction xs as [|j xs IH];intro D;[cbn;lia|].
 inversion D as [|? ? H T];subst. specialize (IH T). cbn [filter].
 destruct (Nat.eq_dec i j) as [E|E].
 - subst j. assert (same:filter (side s i) xs=filter (side s (S i)) xs).
   { apply filter_ext_in. intros x X. apply change. intro E;subst;contradiction. }
   rewrite same. destruct (side s i i),(side s (S i) i);cbn [length];lia.
 - rewrite (change _ _ _ E). destruct (side s (S i) j);cbn [length];lia.
Qed.
Lemma around n xs s : support n xs -> total s xs n + total s xs 0=length xs.
Proof.
 intros [D F]. unfold total. clear D. induction xs as [|j xs IH];[auto|].
 assert (J:j<n) by (apply F;now left).
 specialize (IH (fun x X=>F x (or_intror X))).
 cbn [filter length]. unfold side,phase,card. cbn [cut bit].
 destruct (Nat.ltb_spec n (S j)),(Nat.ltb_spec 0 (S j));try lia.
 pose proof (Nat.mod_upper_bound (s+j) 2 ltac:(lia)).
 destruct (Nat.eqb_spec (1-(s+j) mod 2) 1),(Nat.eqb_spec ((s+j) mod 2) 1);
   cbn [length];unfold side,phase,card in IH;cbn [cut bit] in IH;lia.
Qed.
Definition balanced s xs b i := total s xs i<=b /\ length xs<=total s xs i + b.
Lemma split_dec n b xs s : (exists i,i<n /\ balanced s xs b i) \/
 (forall i,i<n -> ~balanced s xs b i).
Proof.
 induction n as [|n [W|H]].
 - right. intros;lia.
 - left. destruct W as [i [I V]]. exists i;auto.
 - unfold balanced in *. destruct (le_dec (total s xs n) b),(le_dec (length xs) (total s xs n+b)).
   + left. exists n. auto.
   + right. intros i I. destruct (Nat.eq_dec i n);[subst;lia|apply H;lia].
   + right. intros i I. destruct (Nat.eq_dec i n);[subst;lia|apply H;lia].
   + right. intros i I. destruct (Nat.eq_dec i n);[subst;lia|apply H;lia].
Qed.
Theorem divide n b xs s : support n xs -> 0<n -> length xs<=2*b ->
 exists i,i<n /\ balanced s xs b i.
Proof.
 intros D N L. destruct (split_dec n b xs s) as [W|H];[exact W|exfalso].
 pose proof (around n xs s D) as T. unfold balanced in H.
 destruct (le_dec (total s xs 0) b).
 - assert (all:forall i,i<=n -> total s xs i<=b).
   { induction i;[auto|intro I]. specialize (IHi ltac:(lia)).
     specialize (H i I). pose proof (slow xs s i (proj1 D)). lia. }
   specialize (H 0 N). specialize (all n ltac:(lia));lia.
 - assert (all:forall i,i<=n -> length xs<=total s xs i+b).
   { induction i;[lia|intro I]. specialize (IHi ltac:(lia)).
     specialize (H i I). pose proof (slow xs s i (proj1 D)). lia. }
   specialize (all n ltac:(lia));lia.
Qed.

Definition actual s i j:=qty (card s j) i=?1.
Lemma counts s xs i :
 (if i mod 2=?0 then
   length (filter (actual s i) xs)=total s xs i /\
   length (filter (fun j=>negb (actual s i j)) xs)+total s xs i=length xs
  else
   length (filter (actual s i) xs)+total s xs i=length xs /\
   length (filter (fun j=>negb (actual s i j)) xs)=total s xs i).
Proof.
 unfold total. induction xs as [|j xs IH].
 - destruct (i mod 2=?0);cbn;auto.
 - pose proof (answer (card s j) i ltac:(unfold card;cbn [bit];apply Nat.mod_upper_bound;lia)).
   pose proof (Nat.mod_upper_bound i 2 ltac:(lia)).
   cbn [filter length]. unfold actual,side in *.
   destruct (Nat.eqb_spec (i mod 2) 0),(Nat.eqb_spec (qty (card s j) i) 1),
     (Nat.eqb_spec (phase (card s j) i) 1);cbn [negb length];lia.
Qed.
Lemma retain n xs p : support n xs -> support n (filter p xs).
Proof.
 intros [D B]. split;[apply NoDup_filter;auto|].
 intros i I. apply filter_In in I. apply B;tauto.
Qed.

Theorem locate_iff n s xs : 0<n -> support n xs -> forall q,
 (locates n s xs q <-> length xs<=2^q).
Proof.
 intros N D q. split.
 - intros [t [L F]].
   set (code:=fun j=>logAt n (card s j) t).
   assert (unique:NoDup (map code xs)).
   { destruct D as [X _]. induction X as [|i ys H X I].
     - constructor.
     - cbn. constructor.
       + intro W. apply in_map_iff in W as [j [W J]].
         assert (j=i) by (apply F;[now right|now left|exact W]). subst j;contradiction.
       + apply I. intros a A b B. apply F;now right. }
   assert (sub:incl (map code xs) (seq 0 (2^q))).
   { intros z I. apply in_map_iff in I as [j [<- J]]. apply in_seq. split;[lia|].
     rewrite Nat.add_0_l. apply tree_range;auto. }
   pose proof (NoDup_incl_length unique sub) as C. rewrite length_map,length_seq in C;auto.
 - revert xs D. induction q as [|q IH];intros xs D L.
   + exists leaf. split;[cbn;lia|]. destruct xs as [|j [|h xs]];cbn in *;try lia;intros;intuition congruence.
   + rewrite Nat.pow_succ_r' in L.
     destruct (divide n (2^q) xs s D N ltac:(lia)) as [i [I [X Y]]].
     pose proof (counts s xs i) as C. set (p:=actual s i) in *.
     assert (A:length (filter p xs)<=2^q) by (destruct (i mod 2=?0);lia).
     assert (B:length (filter (fun j=>negb (p j)) xs)<=2^q) by (destruct (i mod 2=?0);lia).
     destruct (IH _ (retain n xs p D) A) as [r [E R]].
     destruct (IH _ (retain n xs (fun j=>negb (p j)) D) B) as [l [G T]].
     exists (ask i l r). split;[cbn [height];lia|]. intros a U b V W.
     cbn [logAt] in W. unfold read in W. rewrite (proj2 (Nat.ltb_lt _ _) I) in W.
     change ((if p a then 2*logAt n (card s a) r+1 else 2*logAt n (card s a) l)=
       (if p b then 2*logAt n (card s b) r+1 else 2*logAt n (card s b) l)) in W.
     destruct (p a) eqn:M,(p b) eqn:K;try lia.
     * apply R;[apply filter_In;auto|apply filter_In;auto|lia].
     * apply T;[apply filter_In;rewrite M;auto|apply filter_In;rewrite K;auto|lia].
Qed.
