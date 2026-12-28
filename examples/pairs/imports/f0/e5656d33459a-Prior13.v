(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 92 92 90 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 151 146 true 82 2493409502955172672831552))) (fork
    (finish (stop 152 149 true 82 2963953820721272565268512))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 150 150 true 81 1774260589120776714584080))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 151 147 true 81 1508710140077963279859760))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 154 true 82 2652298176626158995675144))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 150 148 true 80 72))) (fork
    (finish (stop 150 147 true 80 1162169859632558868791336))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 157 157 true 84 10452822214762135814144024))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 160 158 true 85 19988704528527171518464056))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 77 77 false 80 0)) (fork (fork
    (finish (stop 151 154 true 80 887804898779493300174916))
    (finish (stop 154 157 true 81 1785060624670828948067140)))
    (finish (stop 79 80 false 80 0)))) (fork
    (finish (stop 159 156 true 84 9779265564542942289330212))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 152 154 true 81 1800418767592895727796244))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 153 151 true 81 1770073090191495822049332))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 81 1733951572634468496359436))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 161 158 true 85 20080718192392245583282220))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 153 149 true 81 1591171641906696701345820))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 153 149 true 81 1804870945345908376600636))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 76 75 false 80 0))
    (finish (stop 150 149 true 80 982252228436886204448834))) (fork
    (finish (stop 151 149 true 80 946282816423431025721378))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 154 158 true 81 1852301398888287073468434))
    (finish (stop 80 80 false 80 0)))
    (finish (stop 80 79 false 80 0))) (fork (fork (fork
    (finish (stop 156 161 true 81 1922439946611730593873970))
    (finish (stop 155 160 true 80 865313989385968001164082)))
    (finish (stop 82 87 false 80 0)))
    (finish (stop 81 80 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 159 160 true 84 10273863577799816750034954))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 74))) (fork
    (finish (stop 154 154 true 81 2031920656845554449383466))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 152 149 true 80 1151969480261630901092378))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 155 true 82 2885828242556700571205690))
    (finish (stop 79 77 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 153 154 true 81 2063371493528736181090822))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 154 154 true 81 1813388729421943762059334))) (fork
    (finish (stop 152 151 true 80 1063766930177842235834406))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 81 1237770171213432217403414))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 153 true 81 1209228605624776547893302))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 151 152 true 80 1007832183022168795512846))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 154 152 true 81 1887632313298102087843886))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 157 153 true 83 5423556428581735998947358))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 149 true 80 1190036353683150593851454))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 76 74 false 80 0))
    (finish (stop 154 152 true 82 3097872412762487260184641))) (fork
    (finish (stop 153 152 true 81 1724051666528133827264545))
    (finish (stop 78 76 false 80 0)))) (fork (fork (fork
    (finish (stop 153 156 true 81 1701751003552315891253265))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 158 156 true 83 5682490477199429717721137))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 158 true 80 1183909282265882516407305))
    (finish (stop 81 85 false 80 0)))
    (finish (stop 154 156 true 80 73))) (fork
    (finish (stop 154 155 true 80 1103270925149953949958185))
    (finish (stop 81 83 false 80 0)))) (fork (fork (fork
    (finish (stop 154 159 true 80 1183070760546829430947865))
    (finish (stop 82 84 false 80 0)))
    (finish (stop 82 83 false 80 0))) (fork
    (finish (stop 158 160 true 81 1355221974889231011545145)) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 90 100 false 80 0))
    (finish (stop 159 175 true 81 1724693336747585671520377)))
    (finish (stop 89 99 false 80 0)))
    (finish (stop 88 93 false 80 0)))
    (finish (stop 87 92 false 80 0)))
    (finish (stop 86 90 false 80 0)))
    (finish (stop 85 89 false 80 0)))
    (finish (stop 84 86 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 154 156 true 81 1322236412722441792198405))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 155 155 true 81 1511157274518286468382789))) (fork
    (finish (stop 155 154 true 81 1383022209828161583054885))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 156 157 true 82 2482722698947212364218389))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 157 157 true 82 3062018211293877191573557))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 156 156 true 82 2808212058997632116588557))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 153 true 80 77))) (fork (fork
    (finish (stop 172 169 true 90 619330962829767614241177645))
    (finish (stop 80 80 false 80 0)))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 155 152 true 81 2061051943695610248429597))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 152 true 81 1218370552580368465133629))
    (finish (stop 80 78 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 78 77 false 80 0))
    (finish (stop 154 152 true 81 1737830865696029438640195))) (fork (fork
    (finish (stop 156 158 true 81 1793895116066670254227491))
    (finish (stop 155 158 true 80 1094303515675609588055971)))
    (finish (stop 81 81 false 80 0)))) (fork (fork (fork
    (finish (stop 154 155 true 81 1374964362906768852910099))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 155 true 81 1928037955007024302391347))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 154 true 81 1268932937996147896082443))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 75))) (fork
    (finish (stop 155 155 true 81 1259726072869469248553003))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 153 150 true 80 967341472497091653664795))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 169 166 true 88 155399681697513483207180347))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 152 154 true 80 1150936582799044702850055))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 153 true 80 71))) (fork
    (finish (stop 153 152 true 80 1170261161210956964954151))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 162 162 true 85 19359361268566634545545239))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 159 158 true 83 5492608840515506782863415))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 154 true 81 1767440137721101648658447))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 79))) (fork
    (finish (stop 155 153 true 81 1622104466900274609389615))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 153 150 true 80 896583637447512395087903))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 152 true 81 1246704751477586336415807))
    (finish (stop 80 78 false 80 0))))))))).

Theorem result : confirms 862346668373792835760188 0 data=true.
Proof. vm_compute;reflexivity. Qed.
