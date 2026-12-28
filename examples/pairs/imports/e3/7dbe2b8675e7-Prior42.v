(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 90 90 91 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 149 145 true 81 1221912327442520699043904))) (fork
    (finish (stop 150 146 true 81 1912397449993063795523616))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 152 153 true 82 2629260948110674765021200))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 151 147 true 81 1423321075991486121639984))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 149 149 true 80 869485745834181551425544))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 152 152 true 81 1700051933833072276930632))) (fork
    (finish (stop 152 151 true 81 1605461198603611990392872))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 151 147 true 81 1676081307248726787489816))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 154 152 true 82 2828712511218477372014648))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 77 78 false 80 0)) (fork
    (finish (stop 79 80 false 80 0))
    (finish (stop 153 156 true 81 2015792874349473202265476))))
    (finish (stop 155 153 true 82 2901894203723396983816260))) (fork
    (finish (stop 155 152 true 82 3153960806455775745540132))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 150 152 true 80 1050981030086423798087700))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 149 true 80 1178539348381617077878836))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 156 158 true 83 4913876918051613353639948))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 153 150 true 81 1496250680070213623349292))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 153 149 true 81 1296629448776746209902620))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 161 158 true 85 20197930382114946770010172))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 77 76 false 80 0))
    (finish (stop 151 150 true 80 1054268317300648293957698))) (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 155 169 true 81 1915280476473882845380642))
    (finish (stop 154 169 true 80 1005389639334050251268130)))
    (finish (stop 86 99 false 80 0)))
    (finish (stop 85 95 false 80 0)))
    (finish (stop 84 93 false 80 0)))
    (finish (stop 83 90 false 80 0)))
    (finish (stop 82 88 false 80 0)))
    (finish (stop 81 82 false 80 0)))
    (finish (stop 80 80 false 80 0)))) (fork (fork (fork
    (finish (stop 157 158 true 83 4915772270570212627054610))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 151 true 80 1085238941434127363080242))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 155 157 true 82 2894737484554969401081866))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 154 155 true 81 1511157274518286468382794))) (fork
    (finish (stop 154 154 true 81 1371156163967792795615274))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 173 173 true 91 1238323578924821197107494938))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 154 true 81 1779206912653359962914874))
    (finish (stop 79 77 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 155 156 true 82 3049508883987719305688582))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 154 154 true 81 2030617587633947441889350))) (fork
    (finish (stop 154 153 true 81 1588632696563782320652326))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 151 153 true 80 991103120392111762964502))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 151 true 80 1150869016098270636671030))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 155 155 true 82 3030305558643367338573838))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 152 150 true 80 890076381575349970927662))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 152 149 true 80 1030064994241122224046110))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 152 true 82 3053305079080404983480382))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 74 71 false 80 0))
    (finish (stop 152 147 true 82 2544174942646021358878785))) (fork
    (finish (stop 151 147 true 81 1711541793699632580132897))
    (finish (stop 76 72 false 80 0)))) (fork (fork (fork
    (finish (stop 149 150 true 80 1051280454158516808056849))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 158 154 true 84 10454804100211230025711665))
    (finish (stop 77 74 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 151 true 81 1372336079799289007581193))
    (finish (stop 78 78 false 80 0)))
    (finish (stop 155 154 true 82 3060093480899530098475081))) (fork
    (finish (stop 155 153 true 82 2524335544636526448082985))
    (finish (stop 78 76 false 80 0)))) (fork (fork (fork
    (finish (stop 162 162 true 86 39418804391865915847737369))
    (finish (stop 78 76 false 80 0)))
    (finish (stop 78 75 false 80 0))) (fork
    (finish (stop 153 152 true 81 1672392194016049411129401))
    (finish (stop 78 75 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 78 79 false 80 0)) (fork (fork
    (finish (stop 81 84 false 80 0))
    (finish (stop 156 160 true 82 2565014245882518173408901)))
    (finish (stop 80 81 false 80 0))))
    (finish (stop 152 151 true 80 1093227840784322866970693))) (fork
    (finish (stop 154 152 true 81 1274142369803844940988453))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 155 true 81 1855128692105055748227093))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 160 157 true 84 10506328171259309271810101))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 154 true 81 1512276744275322046316557))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 150 true 80 77))) (fork
    (finish (stop 154 151 true 81 1764775624732260079501357))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 152 148 true 80 1144720761366285710786589))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 158 156 true 83 5482593699635363254894653))
    (finish (stop 79 77 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 78 77 false 80 0))
    (finish (stop 160 158 true 84 10246354676206412702416963))) (fork
    (finish (stop 153 152 true 80 1185854311215684275666979))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 154 157 true 80 949965915148672060358675))
    (finish (stop 82 82 false 80 0)))
    (finish (stop 82 81 false 80 0))) (fork (fork
    (finish (stop 156 160 true 80 990359814525761523548211))
    (finish (stop 159 163 true 81 1724693336747585671520435)))
    (finish (stop 83 87 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 163 166 true 85 20096813900955275502051339))
    (finish (stop 81 83 false 80 0)))
    (finish (stop 158 158 true 82 2871198821584744289927243))) (fork
    (finish (stop 154 152 true 80 1145703356996747937185835))
    (finish (stop 81 81 false 80 0)))) (fork (fork (fork
    (finish (stop 159 162 true 83 5353502929117631335104539))
    (finish (stop 81 81 false 80 0)))
    (finish (stop 81 80 false 80 0))) (fork
    (finish (stop 156 156 true 81 1791593901298855926825019))
    (finish (stop 81 80 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 81 84 false 80 0)) (fork (fork (fork
    (finish (stop 85 90 false 80 0))
    (finish (stop 159 169 true 82 2776343596500512135896199)))
    (finish (stop 84 88 false 80 0)))
    (finish (stop 83 87 false 80 0))))
    (finish (stop 161 162 true 83 5220576146812392783740999))) (fork
    (finish (stop 155 156 true 80 1193011273699425213480999))
    (finish (stop 82 82 false 80 0)))) (fork (fork (fork
    (finish (stop 156 159 true 81 1564979817085365680865303))
    (finish (stop 82 82 false 80 0)))
    (finish (stop 82 81 false 80 0))) (fork
    (finish (stop 159 160 true 82 2856661274045186366767159))
    (finish (stop 82 81 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 155 159 true 80 1173183988501252614029327))
    (finish (stop 83 87 false 80 0)))
    (finish (stop 164 165 true 84 10275869466724347985002575))) (fork
    (finish (stop 166 165 true 85 19938898417762922601119791))
    (finish (stop 83 85 false 80 0)))) (fork (fork (fork
    (finish (stop 158 158 true 81 1708090012636106568237087))
    (finish (stop 84 86 false 80 0)))
    (finish (stop 84 85 false 80 0))) (fork
    (finish (stop 158 158 true 80 1035996817295638983082047)) (fork
    (finish (stop 86 88 false 80 0))
    (finish (stop 159 165 true 80 1208925819614629174706175)))))))))).

Theorem result : confirms 862346668373792835760217 0 data=true.
Proof. vm_compute;reflexivity. Qed.
