(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 92 92 89 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 149 145 true 81 1888946593147858085478464))) (fork
    (finish (stop 150 146 true 81 1554810604275711969591328))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 150 150 true 81 1573413422370619458060304))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 151 147 true 81 1285165568856524037554224))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 154 true 82 3209523783416914772414472))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 150 148 true 80 72))) (fork
    (finish (stop 152 151 true 81 1603150580512155888517160))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 151 147 true 81 1998913944337702602145816))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 152 151 true 81 1873894049983711091359800))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 77 77 false 80 0)) (fork
    (finish (stop 151 152 true 80 1171146887751672012996676))
    (finish (stop 154 155 true 81 1684518614957755881363140)))) (fork
    (finish (stop 153 151 true 81 1955042951539573726904356))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 150 152 true 80 926609935364036489117716))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 157 155 true 83 5004039888179883157749812))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 81 1692498657881006845165580))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 151 148 true 80 942495989890894631272492))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 151 147 true 80 991316052453016421269532))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 147 true 80 975168678712581736628284))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 76 75 false 80 0))
    (finish (stop 150 149 true 80 982252228436886204448834))) (fork
    (finish (stop 159 156 true 84 9713027778773613277085730))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork (fork
    (finish (stop 154 162 true 80 866949847339830624714770))
    (finish (stop 155 162 true 80 1077900409794004953352466)))
    (finish (stop 82 88 false 80 0)))
    (finish (stop 81 80 false 80 0))) (fork
    (finish (stop 155 155 true 81 1729751666921505342619698))
    (finish (stop 80 79 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 153 true 81 1354229118805393711259658))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 74))) (fork
    (finish (stop 154 154 true 81 1525887767630433128284202))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 150 true 81 1417892690880896130088986))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 154 true 81 1679391580470517579120698))
    (finish (stop 79 77 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 155 156 true 82 2880723192702458579622918))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 152 true 80 70))) (fork
    (finish (stop 158 157 true 83 4948515828147911749795878))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 163 163 true 86 38785039575859134375919638))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 153 true 81 1606121113009743240101942))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 151 152 true 80 955909677367200807911438))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 156 153 true 82 2841979074263297023803438))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 154 151 true 81 1513335137616864783368222))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 149 true 80 1114478489957236270432318))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 76 74 false 80 0))
    (finish (stop 152 149 true 81 1284483683340543498125377))) (fork
    (finish (stop 153 152 true 81 1909181739785600490274849))
    (finish (stop 78 76 false 80 0)))) (fork (fork (fork
    (finish (stop 153 156 true 81 1831141921430653423845393))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 153 true 81 2064005937702182970196017))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 160 163 true 83 4868736949725346839041033))
    (finish (stop 82 86 false 80 0)))
    (finish (stop 155 158 true 80 73))) (fork (fork
    (finish (stop 173 179 true 89 309654285708549123899129897))
    (finish (stop 83 87 false 80 0))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 90 100 false 80 0))
    (finish (stop 159 175 true 81 1724693336747585671520361)))
    (finish (stop 89 99 false 80 0)))
    (finish (stop 88 94 false 80 0)))
    (finish (stop 87 93 false 80 0)))
    (finish (stop 86 91 false 80 0)))
    (finish (stop 85 90 false 80 0)))
    (finish (stop 84 87 false 80 0))))) (fork (fork (fork
    (finish (stop 159 162 true 83 5163755186200506907230233))
    (finish (stop 81 83 false 80 0)))
    (finish (stop 81 82 false 80 0))) (fork
    (finish (stop 154 155 true 80 1192545110877175092871225))
    (finish (stop 81 82 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 158 160 true 83 5541219308899420089905669))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 155 155 true 81 1813388729421943762059333))) (fork
    (finish (stop 163 161 true 85 19442879112794357784117285))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 154 156 true 81 1939056375680171178459157))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 159 158 true 83 5256030788922062541946933))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 80 1035211893523113985048589))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 153 true 80 77))) (fork
    (finish (stop 153 152 true 80 937204775568679167328301))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 155 152 true 81 1548845411415287916396573))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 157 157 true 82 2427296372194997639839805))
    (finish (stop 80 78 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 78 77 false 80 0))
    (finish (stop 156 155 true 82 3248988140214315907022915))) (fork
    (finish (stop 156 156 true 81 1980654433931697814765603)) (fork (fork
    (finish (stop 83 87 false 80 0))
    (finish (stop 159 163 true 82 3150251047251670147294563)))
    (finish (stop 82 82 false 80 0))))) (fork (fork (fork
    (finish (stop 154 155 true 81 1354413892421139539427347))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 155 true 81 1645652602653293120847923))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 80 910827647320567158194187))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 75))) (fork
    (finish (stop 159 158 true 83 4987920694676697458409515))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 158 159 true 83 5346679974606825481830427))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 153 150 true 80 1181772212338128714727483))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 154 155 true 81 1482044329582634581452807))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 153 true 80 71))) (fork
    (finish (stop 153 152 true 80 1208829493890214044631079))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 152 154 true 80 1078688908583684133617687))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 153 152 true 80 955836490923334126534711))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 154 true 81 1213173883706187172020239))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 79))) (fork
    (finish (stop 153 151 true 80 1057723733388145884921903))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 157 153 true 82 2944993853790791453900831))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 153 150 true 80 944473296573929042739263))
    (finish (stop 80 78 false 80 0))))))))).

Theorem result : confirms 862346668373792835760180 0 data=true.
Proof. vm_compute;reflexivity. Qed.
