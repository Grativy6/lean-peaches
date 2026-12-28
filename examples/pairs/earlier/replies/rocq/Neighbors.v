From Stdlib Require Import Arith ZArith Bool Lia.
Require Import Twins Prices EveryChange.
Open Scope Z_scope.
Definition touch i j:=S i=j \/ S j=i.
Definition wide d h w:= -d<2*w /\ 2*w<h.
Definition touching d h w:=
 exists(c i j:nat)(f:Feed),touch i j /\ Valid f /\
 Best(net c f)(S i) /\ Best(net c(edit f j i))(S j) /\
 log(net c f)(net c(edit f j i))i j d h /\
 outcome(net c f)(net c(edit f j i))i j=w.

Theorem firstGone c f i j(pair:touch i j)(old:Best(net c f)(S i)):
 ~Best(net c(edit f i j))(S j).
Proof.
 intro new. unfold touch in pair. unfold edit in new.
 pose proof(reflect c f i)as head.
 pose proof(reflect c(swap f i)j)as tail.
 pose proof(old i ltac:(lia))as lo.
 pose proof(old (S(S i))ltac:(lia))as hi.
 pose proof(new j ltac:(lia))as front.
 pose proof(new (S(S j))ltac:(lia))as endAt.
 rewrite(unchanged_net c(swap f i)j j ltac:(lia))in front.
 rewrite(unchanged_net c(swap f i)j(S(S j))ltac:(lia))in endAt.
 rewrite(unchanged_net c f i(S j)ltac:(lia))in tail.
 destruct pair as[<-|<-];lia.
Qed.
Lemma underPeak (u:Feed)a(h:Best u a) k:u k+u(S(S k))<2*u a.
Proof.
 destruct(Nat.eq_dec k a)as[eq|ne].
 - subst k;pose proof(h(S(S a))ltac:(lia));lia.
 - pose proof(h k ne).
   destruct(Nat.eq_dec (S(S k))a)as[e|x];[rewrite e;lia|specialize(h _ x);lia].
Qed.

Theorem touchBound c f i j d h(pair:touch i j)(old:Best(net c f)(S i))
 (new:Best(net c(edit f j i))(S j))(seen:log(net c f)(net c(edit f j i))i j d h):
 wide d h(outcome(net c f)(net c(edit f j i))i j).
Proof.
 unfold touch in pair.
 pose proof(reflect c f j)as first.
 pose proof(reflect c(swap f j)i)as last.
 pose proof(underPeak _ _ old j)as top.
 pose proof(underPeak _ _ new i)as bot.
 pose proof(seen(S i))as a. pose proof(seen(S j))as b.
 rewrite Nat.eqb_refl in a.
 rewrite(proj2(Nat.eqb_neq(S j)(S i))ltac:(lia)),Nat.eqb_refl in b.
 unfold wide,outcome,edit in *.
 rewrite(unchanged_net c f j(S i)ltac:(lia))in last.
 rewrite(unchanged_net c(swap f j)i i ltac:(lia)),
   (unchanged_net c(swap f j)i(S(S i))ltac:(lia))in bot.
 pose proof(unchanged_net c(swap f j)i(S j)ltac:(lia));lia.
Qed.
