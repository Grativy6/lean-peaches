(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 93 93 86 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 149 145 true 81 1888946593147858085478464))) (fork
    (finish (stop 150 146 true 81 1865954306969487473115168))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 150 150 true 81 1338303374871756067045392))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 151 147 true 81 1265952816529394293014576))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 154 true 82 3124795289378218192867336))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 150 148 true 80 72))) (fork
    (finish (stop 150 147 true 80 1164793255787972316364840))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 157 157 true 84 9911086267358673339678744))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 150 146 true 80 1098245355172371865010232))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 77 77 false 80 0)) (fork (fork
    (finish (stop 155 157 true 82 3003425083105094355910724))
    (finish (stop 152 156 true 80 1068531795465806609189700)))
    (finish (stop 79 80 false 80 0)))) (fork
    (finish (stop 159 156 true 84 10447805830976299276959780))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 150 152 true 80 1059634148346008596119572))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 155 152 true 82 3113176743174601283993652))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 158 159 true 84 9700431045403657558196236))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 151 148 true 80 1080239296907187306102828))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 151 147 true 80 1185842849767023045509148))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 155 150 true 82 3265516422904359665270844))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 75 73 false 80 0))
    (finish (stop 153 149 true 82 2493409502955172672831554))) (fork
    (finish (stop 150 148 true 80 1197620152032035386425378))
    (finish (stop 77 74 false 80 0)))) (fork (fork (fork
    (finish (stop 150 152 true 80 896852489728716342034450))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 159 156 true 84 10278366672185328278700082))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 157 160 true 82 3276133488620396816655370))
    (finish (stop 81 83 false 80 0)))
    (finish (stop 154 157 true 80 74))) (fork (fork (fork (fork (fork
    (finish (stop 157 166 true 81 1400051523488189782163498))
    (finish (stop 158 168 true 81 1950374763927774350894122)))
    (finish (stop 85 92 false 80 0)))
    (finish (stop 84 90 false 80 0)))
    (finish (stop 83 87 false 80 0)))
    (finish (stop 82 85 false 80 0)))) (fork (fork (fork
    (finish (stop 154 158 true 81 1514665026829108587266074))
    (finish (stop 80 80 false 80 0)))
    (finish (stop 80 79 false 80 0))) (fork
    (finish (stop 155 155 true 81 1788448731434288448274490))
    (finish (stop 80 79 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 78 80 false 80 0)) (fork
    (finish (stop 80 82 false 80 0))
    (finish (stop 154 158 true 81 1473306532417449598015878))))
    (finish (stop 152 152 true 80 1057810092162800527867974))) (fork
    (finish (stop 154 153 true 81 1894449495001759762874406))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 81 1778442773454337733558294))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 153 true 81 1378803290912504175132726))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 151 152 true 80 905662455515624098562062))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 152 150 true 80 1054358319768876456345646))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 154 151 true 81 1323680441480426444292126))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 149 true 80 1090866657542888044363838))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 75 73 false 80 0))
    (finish (stop 153 151 true 82 3097872412762487260184641))) (fork
    (finish (stop 154 151 true 82 2505750052029561003048993))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 150 151 true 80 882463203035568453713937))
    (finish (stop 78 76 false 80 0)))
    (finish (stop 78 75 false 80 0))) (fork
    (finish (stop 153 152 true 81 1611447272591054820343857))
    (finish (stop 78 75 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 156 true 81 1379422739669046173495305))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 150 true 80 73))) (fork
    (finish (stop 156 154 true 82 2996938826852583667138601))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 157 159 true 83 5295822672774222288257049))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 148 true 80 865078510080683132583993))
    (finish (stop 79 77 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 79 80 false 80 0))
    (finish (stop 153 154 true 80 1133367955888714851287109))) (fork (fork (fork
    (finish (stop 157 163 true 81 1745052360879488102301733))
    (finish (stop 158 163 true 81 1363271293704839660155685)))
    (finish (stop 83 86 false 80 0)))
    (finish (stop 82 83 false 80 0)))) (fork (fork (fork
    (finish (stop 155 158 true 81 1541647802669668149231637))
    (finish (stop 81 82 false 80 0)))
    (finish (stop 81 81 false 80 0))) (fork
    (finish (stop 156 155 true 81 1914529930342283274616885))
    (finish (stop 81 81 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 157 163 true 81 1845933849462146800807949))
    (finish (stop 83 87 false 80 0)))
    (finish (stop 156 157 true 80 77))) (fork
    (finish (stop 159 162 true 81 1918540442642013717790765)) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 91 100 false 80 0))
    (finish (stop 160 176 true 81 1724693336747585671520365)))
    (finish (stop 90 98 false 80 0)))
    (finish (stop 89 97 false 80 0)))
    (finish (stop 88 94 false 80 0)))
    (finish (stop 87 93 false 80 0)))
    (finish (stop 86 91 false 80 0)))
    (finish (stop 85 90 false 80 0))))) (fork (fork
    (finish (stop 155 154 true 80 1120400797756692602290205))
    (finish (stop 82 82 false 80 0))) (fork
    (finish (stop 157 159 true 81 1622723182676081836556349))
    (finish (stop 82 82 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 78 77 false 80 0))
    (finish (stop 160 158 true 84 10200311602998433661583427))) (fork (fork (fork
    (finish (stop 166 172 true 86 38927230334108652300927011))
    (finish (stop 159 163 true 82 2674730257098191946376995)))
    (finish (stop 82 83 false 80 0)))
    (finish (stop 81 81 false 80 0)))) (fork (fork (fork
    (finish (stop 156 158 true 82 2909960513759116246646803))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 153 152 true 80 1166673795508177324736563))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 80 1013632476731857431117835))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 75))) (fork
    (finish (stop 153 151 true 80 1011820028363129218924587))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 154 151 true 81 1694408831003258563592219))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 153 150 true 80 1094408432405040278274107))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 154 155 true 81 1243577712352992885065735))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 153 true 80 71))) (fork
    (finish (stop 153 152 true 80 1170587942808937293676583))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 154 155 true 81 1603651328362927999680535))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 157 155 true 82 2890235861468812547194935))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 80 950641509034708315930639))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 79))) (fork
    (finish (stop 155 153 true 81 1621749092357278430920751))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 153 150 true 80 937960177057245540909087))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 153 150 true 80 944473296573929042739263))
    (finish (stop 80 78 false 80 0))))))))).

Theorem result : confirms 862346668373792835760182 0 data=true.
Proof. vm_compute;reflexivity. Qed.
