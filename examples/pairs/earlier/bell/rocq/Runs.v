From Stdlib Require Import Arith Lia Bool.
Require Import Bell Covers.
Definition MapN:=nat->nat.
Definition Mask:=nat->bool.
Definition inPlay n (p:Mask) x :=x<n /\ p x=true.
Definition Runs n p l b (a f:MapN) :=
 (forall j,j<l -> inPlay n p (a j) /\ f (a j)=j) /\
 (forall x,inPlay n p x -> f x<l /\ x mod 2=(b+f x) mod 2 /\
    forall j,j<l -> (a j<=x <-> j<=f x)).
Definition turns l:= if l mod 2=?1 then l else l-1.
Definition Size n p r:= exists l b a f,Runs n p l b a f /\ r=turns l.

Theorem scan n (p:Mask) : exists l b a f,Runs n p l b a f.
Proof.
 unfold Runs,inPlay. induction n as [|n [l [b [a [f [H G]]]]]].
 - exists 0,0,(fun i=>i),(fun i=>i). split;intros;lia.
 - destruct (p n) eqn:Live.
   + destruct (Nat.eq_dec l 0) as [Z|Z].
     * exists 1,n,(fun _=>n),(fun _=>0). split.
       -- intros;auto; repeat split;auto;lia.
       -- intros x [X U]. assert (E:x=n).
          { destruct (lt_dec x n) as [T|T];[specialize (G x (conj T U));lia|lia]. }
          subst x; rewrite Nat.add_0_r. repeat split;auto;lia.
     * destruct (Nat.eq_dec (n mod 2) ((b+l) mod 2)) as [fresh|fresh].
       -- exists (S l),b,(fun j=>if j=?l then n else a j),(fun x=>if x=?n then l else f x).
          split.
          ++ intros j J. destruct (Nat.eqb_spec j l).
             ** subst j;rewrite Nat.eqb_refl. auto.
             ** destruct (H j ltac:(lia)) as [[A T] B].
                destruct (Nat.eqb_spec (a j) n);repeat split;auto;lia.
          ++ intros x [X U]. destruct (Nat.eqb_spec x n).
             ** subst x. split;[lia|]. split;[assumption|].
                intros j J. destruct (Nat.eqb_spec j l);[lia|].
                specialize (H j ltac:(lia));lia.
             ** destruct (G x (conj (ltac:(lia):x<n) U)) as [A [T B]].
                split;[lia|]. split;[auto|]. intros j J. destruct (Nat.eqb_spec j l);[lia|apply B;lia].
       -- exists l,b,a,(fun x=>if x=?n then l-1 else f x). split.
          ++ intros j J. destruct (H j J) as [[A T] B].
             destruct (Nat.eqb_spec (a j) n);repeat split;auto;lia.
          ++ intros x [X U]. destruct (Nat.eqb_spec x n).
             ** subst x. split;[lia|]. split.
                --- par n;par (b+l);par (b+(l-1));lia.
                --- intros j J. specialize (H j J);lia.
             ** apply G;split;auto;lia.
   + exists l,b,a,f. split.
     * intros j J. specialize (H j J). intuition lia.
     * intros x [X U]. apply G. split;[destruct (Nat.eq_dec x n);[congruence|lia]|auto].
Qed.
Theorem exists_size n p : exists r,Size n p r.
Proof.
 destruct (scan n p) as [l [b [a [f H]]]]. exists (turns l),l,b,a,f;auto.
Qed.
Lemma sorted n p l b a f i j : Runs n p l b a f -> i<l -> j<l -> (a i<=a j <-> i<=j).
Proof.
 intros [H G] I J. destruct (H j J) as [A B].
 rewrite (proj2 (proj2 (G _ A)) i I),B;tauto.
Qed.
Lemma color n p l b a f i : Runs n p l b a f -> i<l -> a i mod 2=(b+i)mod 2.
Proof.
 intros [H G] I. destruct (H i I) as [A B]. rewrite (proj1 (proj2 (G _ A))),B;auto.
Qed.
Lemma odd l : 0<l -> turns l mod 2=1 /\ turns l<=l /\ l<=turns l+1.
Proof.
 unfold turns. intro. destruct (Nat.eqb_spec (l mod 2) 1);[lia|par l;par (l-1);lia].
Qed.
Theorem privacy n p r s : Size n p r -> 0<n ->
 (Private n s (inPlay n p) <-> 3<=r).
Proof.
 intros [l [b [a [f [H ->]]]]] N.
 rewrite (private_iff n s (inPlay n p) N (fun i E=>proj1 E)).
 split.
 - intros [x [y [w [X [Y [W [I [J [A B]]]]]]]]].
   destruct H as [_ H]. destruct (H x X) as [rx [cx tx]], (H y Y) as [ry [cy ty]], (H w W) as [rw [cw tw]].
   pose proof (tx _ rx). pose proof (ty _ rx). pose proof (ty _ ry). pose proof (tw _ ry).
   assert (f x<f y) by (destruct (Nat.eq_dec (f x) (f y));[congruence|lia]).
   assert (f y<f w) by (destruct (Nat.eq_dec (f y) (f w));[congruence|lia]).
   unfold turns. destruct (Nat.eqb_spec (l mod 2) 1);[lia|par l;lia].
 - intro S. assert (2<l) by (unfold turns in S;destruct (l mod 2=?1);lia).
   exists (a 0),(a 1),(a 2).
   pose proof (sorted _ _ _ _ _ _ 1 0 H ltac:(lia) ltac:(lia)).
   pose proof (sorted _ _ _ _ _ _ 2 1 H ltac:(lia) ltac:(lia)).
   pose proof (color _ _ _ _ _ _ 0 H ltac:(lia)).
   pose proof (color _ _ _ _ _ _ 1 H ltac:(lia)).
   pose proof (color _ _ _ _ _ _ 2 H ltac:(lia)).
   par (b+0);par (b+1);par (b+2).
   split;[apply (proj1 H);lia|]. split;[apply (proj1 H);lia|].
   split;[apply (proj1 H);lia|lia].
Qed.
