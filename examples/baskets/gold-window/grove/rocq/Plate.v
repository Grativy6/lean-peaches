From Stdlib Require Import List ZArith Ring Bool Lia.
Require Import Dial Fence Shell Sector Direction Sieve Race Horizon Shift Weave Echo Double.
Import ListNotations.
Open Scope Z_scope.

Theorem third :display 3 5=display 3 18.
Proof. vm_compute;reflexivity. Qed.
Theorem fourth :display 4 8=display 4 21.
Proof. vm_compute;reflexivity. Qed.
Theorem through (m:Z)(h:0<m):Block 377 m<->87<=m.
Proof. exact(all377 h). Qed.
Theorem drift (m:Z)(h:0<m):Block 17 m<->5<=m.
Proof. exact(all17 h). Qed.
Theorem from_one (m:Z)(h:0<m):SafeThrough 17 m<->3<=m.
Proof. exact(tiny h). Qed.
Theorem coarser :SafeThrough 24 5.
Proof. exact(proj1 contrary). Qed.
Theorem finer :~ SafeThrough 24 6.
Proof. exact(proj2 contrary). Qed.
Theorem projected :points 28=12%nat.
Proof. vm_compute;reflexivity. Qed.
Theorem scaled :unscaled 7 28=true.
Proof. exact(proj1 scale_echo). Qed.
Theorem phase :unscaled 7 21=false.
Proof. exact(proj2 scale_echo). Qed.
Theorem middle :tally routes49 (7,0)=2%nat.
Proof. vm_compute;reflexivity. Qed.
Theorem mixed_prime :tally routes91 (1,9)=2%nat.
Proof. vm_compute;reflexivity. Qed.
Theorem split :mul seven (star seven)=(7,0).
Proof. vm_compute;reflexivity. Qed.
Theorem difference :fib 22=17711.
Proof. vm_compute;reflexivity. Qed.
Theorem changed :display 10000 7921=(3,3167).
Proof. vm_compute;reflexivity. Qed.
