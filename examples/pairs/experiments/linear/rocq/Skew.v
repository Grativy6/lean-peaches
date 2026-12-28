From Stdlib Require Import Arith Lia.
Require Import Diamond Bands.
Definition step L t:=2*L-(2*t+1).
Definition skew L t x y:=(x+step L t*y)mod marks L(2*t+1).
Theorem oddSize L t(cap:2*t+1<=L):marks L(2*t+1)=step L t*t+(L-t).
Proof.
 assert(h:(2*t+1)*(2*t+1)/2=2*t*(t+1)).
 { symmetry;apply(Nat.div_unique _ _ _ 1);nia. }
 unfold marks,step;rewrite h;nia.
Qed.

Theorem base L t(cap:2*t+1<=L):L<=marks L(2*t+1).
Proof. rewrite oddSize by assumption. unfold step;nia. Qed.
Theorem skewFits L t(cap:2*t+1<=L)x y:skew L t x y<marks L(2*t+1).
Proof. pose proof(base _ _ cap);apply Nat.mod_upper_bound;lia. Qed.

Theorem interval L t j(cap:2*t+1<=L)(pos:0<j)(lt:j<2*t+1):
 let a:=step L t in let m:=marks L(2*t+1)in
 (L<=a*j /\ a*j+L<=m+j) \/ (m+L<=a*j+j /\ a*j+L<=2*m).
Proof.
 cbv zeta. rewrite oddSize by assumption.
 assert(val:L<=step L t)by(unfold step;lia).
 assert(s:step L t+2*t+1=2*L)by(unfold step;lia).
 destruct(Nat.le_gt_cases j t);[left|right];nia.
Qed.

Theorem skewSafe L t x y u v(cap:2*t+1<=L)(le:y<=v)(short:gap y v<2*t+1)
 (nearby:gap x u+gap y v<L)(same:skew L t x y=skew L t u v):x=u /\ y=v.
Proof.
 unfold skew in same. pose proof(base _ _ cap)as m. unfold gap in nearby,short.
 destruct(Nat.eq_dec y v)as[->|lt].
 - pose proof(closeMod (marks L(2*t+1)) (x+step L t*v) (u+step L t*v)
    ltac:(unfold gap;lia) same);lia.
 - assert(factor:step L t*v=step L t*y+step L t*(v-y))by nia.
   destruct(interval L t(v-y)cap ltac:(lia) ltac:(lia))as[[p q]|[p q]].
   + exfalso. revert same;apply noWrap;lia.
   + rewrite <-(lap (x+step L t*y)(marks L(2*t+1))1 ltac:(lia))in same.
     exfalso. revert same;apply noWrap;lia.
Qed.
