(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 96 96 86 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 147 143 true 80 962182170884690212290624))) (fork
    (finish (stop 152 149 true 82 2684878189360700664578080))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 158 157 true 85 19439659534008600930287632))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 153 150 true 82 2663586463628267811242032))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 149 149 true 80 1083209157534483751878664))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 150 148 true 80 72))) (fork
    (finish (stop 156 154 true 83 5457028953652043572052008))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 82 2531219383843046255755288))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 152 151 true 81 1288085410120935288078392))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 77 77 false 80 0)) (fork (fork
    (finish (stop 153 156 true 81 1524438930251357345546308))
    (finish (stop 152 156 true 80 900432990710698689687364)))
    (finish (stop 79 80 false 80 0)))) (fork
    (finish (stop 155 152 true 82 2808166422403365795266596))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 150 152 true 80 1067270136741786439122964))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 153 151 true 81 1996010270772569678282804))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 150 151 true 80 997347639487262195318796))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 151 148 true 80 943150263415347297124396))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 153 149 true 81 1695786902323997135863836))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 157 155 true 83 5337860545633038112915516))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 75 73 false 80 0))
    (finish (stop 151 148 true 81 1349416222480001119813698))) (fork
    (finish (stop 152 149 true 81 2065614129166518927228962))
    (finish (stop 77 74 false 80 0)))) (fork (fork (fork
    (finish (stop 152 153 true 81 1292818915396271420211218))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 149 true 80 1124573344550784256180274))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 154 true 80 1030516227022385516716042))
    (finish (stop 80 82 false 80 0)))
    (finish (stop 153 152 true 80 74))) (fork
    (finish (stop 153 151 true 80 897088675240797066493994))
    (finish (stop 80 80 false 80 0)))) (fork (fork (fork
    (finish (stop 161 165 true 83 5291085402831394992816154)) (fork (fork (fork
    (finish (stop 86 92 false 80 0))
    (finish (stop 156 168 true 80 1050628969479221994355866)))
    (finish (stop 85 89 false 80 0)))
    (finish (stop 84 88 false 80 0))))
    (finish (stop 82 84 false 80 0))) (fork
    (finish (stop 156 157 true 81 1745109259154612463599674))
    (finish (stop 81 80 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 78 80 false 80 0)) (fork (fork (fork (fork (fork (fork
    (finish (stop 85 90 false 80 0))
    (finish (stop 156 169 true 82 2840979595101473601249414)))
    (finish (stop 84 89 false 80 0)))
    (finish (stop 83 87 false 80 0)))
    (finish (stop 82 86 false 80 0)))
    (finish (stop 81 83 false 80 0)))
    (finish (stop 80 82 false 80 0))))
    (finish (stop 154 154 true 81 1999922205495294748000326))) (fork
    (finish (stop 154 153 true 81 1759881377743989723103270))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 81 1499728565450060037357590))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 153 true 81 1892114100866577321689142))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 153 true 81 1896540437948709903532046))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 154 152 true 81 1244986064143891164037166))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 154 151 true 81 1813427799960139428003870))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 151 true 81 1550190584978255879602238))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 74 71 false 80 0))
    (finish (stop 152 147 true 82 3115581287073248429736001))) (fork
    (finish (stop 149 146 true 80 1082798009098378290397217))
    (finish (stop 76 72 false 80 0)))) (fork (fork (fork
    (finish (stop 151 151 true 81 1950071411530927400026129))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 154 151 true 82 3255810391088240338665521))
    (finish (stop 77 74 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 151 true 81 1830700371185323890753545))
    (finish (stop 78 78 false 80 0)))
    (finish (stop 151 149 true 80 73))) (fork
    (finish (stop 155 153 true 82 3212085738387703074914345))
    (finish (stop 78 76 false 80 0)))) (fork (fork (fork
    (finish (stop 156 156 true 83 4907050105497547066834969))
    (finish (stop 78 76 false 80 0)))
    (finish (stop 78 75 false 80 0))) (fork
    (finish (stop 151 147 true 80 1179341853806417481302073))
    (finish (stop 78 75 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 78 78 false 80 0)) (fork
    (finish (stop 154 155 true 81 1234308539460053517729861))
    (finish (stop 153 155 true 80 904514812856714974092741)))) (fork
    (finish (stop 156 153 true 82 2603561288248928413679653))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 163 163 true 86 39281361035058896839901205))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 152 true 81 1446434350919885179060277))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 151 152 true 80 1123749135547198016716813))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 150 true 80 77))) (fork
    (finish (stop 160 157 true 84 9831570621191449298862125))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 152 148 true 80 1081192957683215099756573))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 151 true 82 3237661839353058242330685))
    (finish (stop 79 77 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 76 74 false 80 0))
    (finish (stop 156 153 true 83 5571211858165463940857923))) (fork
    (finish (stop 151 149 true 80 1192101138576992509100067))
    (finish (stop 78 75 false 80 0)))) (fork (fork (fork
    (finish (stop 155 157 true 82 2884890404785441034207251))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 164 162 true 86 39453430426547729320640563))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 80 1088275505832282103398411))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 75))) (fork
    (finish (stop 153 151 true 80 1017156693434996570980395))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 153 150 true 80 1020681398331877573525531))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 153 150 true 80 915996135410139922432059))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 80 81 false 80 0))
    (finish (stop 156 156 true 81 1807485771318356705542215))) (fork
    (finish (stop 159 160 true 82 2675901055954003311984679))
    (finish (stop 82 82 false 80 0)))) (fork (fork (fork
    (finish (stop 157 163 true 80 918218310032123946336279))
    (finish (stop 85 88 false 80 0))) (fork
    (finish (stop 86 88 false 80 0))
    (finish (stop 161 167 true 81 1720004085395650812678359)))) (fork
    (finish (stop 159 162 true 81 1218591688329271611228215))
    (finish (stop 84 85 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 164 172 true 82 2964535027345415794009103)) (fork (fork (fork (fork (fork (fork
    (finish (stop 94 106 false 80 0))
    (finish (stop 163 184 true 81 1724693336747585671520399)))
    (finish (stop 93 105 false 80 0)))
    (finish (stop 92 103 false 80 0)))
    (finish (stop 91 102 false 80 0)))
    (finish (stop 90 99 false 80 0)))
    (finish (stop 89 98 false 80 0))))
    (finish (stop 160 166 true 80 79))) (fork
    (finish (stop 161 165 true 81 1798031566420583938785327))
    (finish (stop 86 89 false 80 0)))) (fork (fork (fork
    (finish (stop 160 167 true 81 1415477749326998602252319))
    (finish (stop 86 89 false 80 0)))
    (finish (stop 86 88 false 80 0))) (fork
    (finish (stop 162 166 true 81 1253207805224321256783935)) (fork
    (finish (stop 88 93 false 80 0))
    (finish (stop 161 168 true 80 1208925819614629174706175)))))))))).

Theorem result : confirms 862346668373792835760199 0 data=true.
Proof. vm_compute;reflexivity. Qed.
