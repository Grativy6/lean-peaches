From Stdlib Require Import Arith ZArith Bool Lia List.
Open Scope Z_scope.

(* The cumulative benefit after t replies, with an option to read zero. *)
Definition Feed:=nat->Z.
Definition gain(f:Feed)i:=f(S i)-f i.
Definition Valid(f:Feed):=f 0%nat=0 /\ forall i,f i<=f(S i).
Definition net(c:nat)(f:Feed):Feed:=fun t=>f t-Z.of_nat c*Z.of_nat t.
Definition Best(u:Feed)a:=forall t,t<>a->u t<u a.
Definition swap(f:Feed)(i:nat):Feed:=
 fun t=>if Nat.eqb t(S i) then f i+gain f(S i)else f t.
Lemma unchanged f i t(h:t<>S i):swap f i t=f t.
Proof. unfold swap;now rewrite(proj2(Nat.eqb_neq _ _)h). Qed.
Lemma unchanged_net c f i t(h:t<>S i):net c(swap f i)t=net c f t.
Proof. unfold net;now rewrite unchanged. Qed.
Lemma moved_up f i:gain(swap f i)i=gain f(S i).
Proof.
 unfold gain,swap,gain. rewrite Nat.eqb_refl,(proj2(Nat.eqb_neq i(S i))ltac:(lia));lia.
Qed.
Lemma moved_down f i:gain(swap f i)(S i)=gain f i.
Proof.
 unfold gain,swap,gain;rewrite Nat.eqb_refl,(proj2(Nat.eqb_neq(S(S i))(S i))ltac:(lia));lia.
Qed.
Lemma same_replies f i t(h:t<>i)(k:t<>S i):gain(swap f i)t=gain f t.
Proof. unfold gain;rewrite !unchanged by lia;reflexivity. Qed.
Theorem valid_swap f i(h:Valid f):Valid(swap f i).
Proof.
 destruct h as[start ok]. split;[now rewrite unchanged by lia|].
 intro t;assert(all:forall j,0<=gain f j)by(intro j;specialize(ok j);unfold gain;lia).
 assert(p:0<=gain(swap f i)t).
 { destruct(Nat.eq_dec t i)as[->|ne];[rewrite moved_up;apply all|].
   destruct(Nat.eq_dec t(S i))as[->|other];[rewrite moved_down;apply all|].
   rewrite same_replies by lia;apply all. }
 unfold gain in p;lia.
Qed.
Theorem direction c f i a b(old:Best(net c f)a)(new:Best(net c(swap f i))b)(diff:a<>b):
 (a=S i /\ net c(swap f i)b<net c f a) \/ (b=S i /\ net c f a<net c(swap f i)b).
Proof.
 specialize(old b ltac:(congruence));specialize(new a diff).
 destruct(Nat.eq_dec a(S i))as[e|ne].
 - left;split;[assumption|]. now rewrite unchanged_net by congruence.
 - right;rewrite unchanged_net in new by assumption. split;[|assumption].
   destruct(Nat.eq_dec b(S i))as[eq|other];[exact eq|].
   rewrite unchanged_net in new by assumption;lia.
Qed.

(* The branch p=false in OneMore.Twins. *)
Definition before (n:nat):Feed:=fun t=>
 if Nat.eqb t 0 then 0 else if Nat.eqb t 1 then 6
 else if Nat.ltb t n then 4*Z.of_nat t-1
 else if Nat.eqb t n then 4*Z.of_nat n+1 else 4*(Z.of_nat n+1).
Definition after n:=swap(before n)0%nat.
Theorem valid n(hn:(3<=n)%nat):Valid(before n).
Proof.
 split;[reflexivity|]. intro i;unfold before.
 repeat match goal with
 | |- context[Nat.eqb ?x ?y]=>destruct(Nat.eqb_spec x y);try lia
 | |- context[Nat.ltb ?x ?y]=>destruct(Nat.ltb_spec x y);try lia
 end.
Qed.
Theorem old_best n(hn:(3<=n)%nat):Best(net 4(before n))1%nat /\ net 4(before n)1%nat=2.
Proof.
 assert(h:net 4(before n)1%nat=2)by reflexivity.
 split;[|assumption]. intros t ne;rewrite h;unfold net,before.
 destruct(Nat.eqb_spec t 0),(Nat.eqb_spec t 1),(Nat.ltb_spec t n),(Nat.eqb_spec t n);lia.
Qed.
Theorem new_best n(hn:(3<=n)%nat):Best(net 4(after n))n /\ net 4(after n)n=1.
Proof.
 assert(h:net 4(after n)n=1).
 { unfold after;rewrite unchanged_net by lia;unfold net,before.
   rewrite(proj2(Nat.eqb_neq n 0)ltac:(lia)),(proj2(Nat.eqb_neq n 1)ltac:(lia)),
    Nat.ltb_irrefl,Nat.eqb_refl;lia. }
 split;[|assumption]. intros t ne;rewrite h;unfold after.
 destruct(Nat.eq_dec t 1)as[->|other].
 - unfold net,swap,gain,before. cbn[Nat.eqb].
   rewrite(proj2(Nat.ltb_lt 2 n)ltac:(lia));lia.
 - rewrite unchanged_net by assumption. unfold net,before.
   destruct(Nat.eqb_spec t 0),(Nat.eqb_spec t 1),(Nat.ltb_spec t n),(Nat.eqb_spec t n);lia.
Qed.
Theorem one_more_reply n(hn:(3<=n)%nat):
 Valid(before n) /\ Valid(after n) /\
 Best(net 4(before n))1%nat /\ Best(net 4(after n))n /\ (1<n)%nat /\
 net 4(before n)1%nat=2 /\ net 4(after n)n=1 /\
 forall t, net 4(after n)t<net 4(before n)1%nat.
Proof.
 destruct(old_best n hn)as[o x]. destruct(new_best n hn)as[b y].
 pose proof(valid n hn)as v. pose proof(valid_swap (before n)0 v)as u.
 change (Valid(after n))in u.
 split;[exact v|split;[exact u|split;[exact o|split;[exact b|]]]].
 split;[lia|split;[exact x|split;[exact y|]]].
 intro t;destruct(Nat.eq_dec t n)as[->|diff];[lia|specialize(b t diff);lia].
Qed.
