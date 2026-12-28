From Stdlib Require Import Arith ZArith Lia.
Require Import Twins.
Open Scope Z_scope.

Definition apart i j:=(S i<j \/ S j<i)%nat.
Definition edit f i j:=swap(swap f i)j.
Definition pulse (u v:Feed)i:=
 u i=v i /\ u(S(S i))=v(S(S i)) /\ u(S i)+v(S i)=u i+u(S(S i)).
Definition outcome (u v:Feed)i j:=v(S j)-u(S i).
Definition dropAt(u v:Feed)i:=u(S i)-v(S i).
Definition within d h w:= -(d/2)<w /\ w<h/2.
Definition log (u v:Feed)i j d h:=
 forall t,v t-u t=if Nat.eqb t(S i)then -d else if Nat.eqb t(S j)then h else 0.

Theorem reflect c f i:
 net c f(S i)+net c(swap f i)(S i)=net c f i+net c f(S(S i)).
Proof. unfold net,swap,gain. rewrite Nat.eqb_refl,!Nat2Z.inj_succ;nia. Qed.

Theorem pulses c f i j(sep:apart i j):
 pulse(net c f)(net c(edit f i j))i /\ pulse(net c(edit f i j))(net c f)j.
Proof.
 unfold apart in sep. unfold edit.
 assert(same:forall t,t<>S i->t<>S j->net c(swap(swap f i)j)t=net c f t).
 { intros;now rewrite !unchanged_net. }
 split;unfold pulse.
 - split;[symmetry;apply same;lia|split;[symmetry;apply same;lia|]].
   rewrite(unchanged_net c (swap f i)j(S i)ltac:(lia));apply reflect.
 - split;[apply same;lia|split;[apply same;lia|]].
   pose proof(reflect c (swap f i) j)as p.
   rewrite (unchanged_net c f i (S j)ltac:(lia)),
     (unchanged_net c f i j ltac:(lia)),(unchanged_net c f i (S(S j))ltac:(lia)) in p.
   rewrite(same j ltac:(lia) ltac:(lia)),(same(S(S j))ltac:(lia)ltac:(lia));lia.
Qed.
Theorem completeLog c f i j(sep:apart i j):
 let u:=net c f in let v:=net c(edit f i j)in log u v i j(dropAt u v i)(dropAt v u j).
Proof.
 intros u v t. destruct(Nat.eqb_spec t(S i))as[->|x];[unfold dropAt;lia|].
 destruct(Nat.eqb_spec t(S j))as[->|y];[reflexivity|].
 unfold u,v,edit;rewrite !unchanged_net by assumption;lia.
Qed.

Theorem localPrice i j u v(sep:apart i j)(peak:pulse u v i)
 (old:Best u(S i))(new:Best v(S j)):
 2<=dropAt u v i /\ -(dropAt u v i/2)<outcome u v i j.
Proof.
 unfold apart in sep. destruct peak as[eq[l r]].
 pose proof(old i ltac:(lia)). pose proof(old (S(S i))ltac:(lia)).
 pose proof(new i ltac:(lia)). pose proof(new (S(S i))ltac:(lia)).
 pose proof(Z.div_mod (dropAt u v i) 2 ltac:(lia)).
 pose proof(Z.mod_pos_bound (dropAt u v i) 2 ltac:(lia)).
 unfold dropAt,outcome in *;lia.
Qed.

Theorem limit c f i j(sep:apart i j)(old:Best(net c f)(S i))
 (new:Best(net c(edit f i j))(S j)):
 let u:=net c f in let v:=net c(edit f i j)in
 2<=dropAt u v i /\ 2<=dropAt v u j /\
 within (dropAt u v i)(dropAt v u j)(outcome u v i j).
Proof.
 destruct(pulses c f _ _ sep)as[l r].
 destruct(localPrice _ _ _ _ sep l old new)as[a b].
 assert(rev:apart j i)by(unfold apart in *;tauto).
 destruct(localPrice _ _ _ _ rev r new old)as[e g].
 cbv zeta;unfold within,outcome in *;lia.
Qed.

Theorem fromLog c f i j d h(sep:apart i j)(old:Best(net c f)(S i))
 (new:Best(net c(edit f i j))(S j))
 (seen:log(net c f)(net c(edit f i j))i j d h):
 within d h(outcome(net c f)(net c(edit f i j))i j).
Proof.
 pose proof(seen(S i))as l. pose proof(seen(S j))as r.
 pose proof(proj2(proj2(limit _ _ _ _ sep old new)))as rule.
 unfold apart in sep. rewrite Nat.eqb_refl in l.
 rewrite(proj2(Nat.eqb_neq(S j)(S i))ltac:(lia)),Nat.eqb_refl in r.
 assert(d=dropAt(net c f)(net c(edit f i j))i)by(unfold dropAt;lia).
 assert(h=dropAt(net c(edit f i j))(net c f)j)by(unfold dropAt;lia).
 now subst.
Qed.
