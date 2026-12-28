(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 87 87 90 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 149 145 true 81 1401362253791567217164352))) (fork
    (finish (stop 150 146 true 81 1247336832441476907532320))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 152 153 true 82 2436339289791081661595664))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 153 150 true 82 3206557971721003789713456))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 163 162 true 87 77577330604900399931207688))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 156 155 true 83 5666839779443574256435272))) (fork (fork
    (finish (stop 169 170 true 90 619107007058121069749600296))
    (finish (stop 77 76 false 80 0)))
    (finish (stop 77 75 false 80 0)))) (fork (fork
    (finish (stop 150 146 true 80 1022279601511628202311704))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 152 151 true 81 1773557597280786412732472))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 77 77 false 80 0)) (fork
    (finish (stop 151 152 true 80 864783362175503779758148))
    (finish (stop 152 154 true 80 880030816669488181735620)))) (fork
    (finish (stop 153 151 true 81 1415651560079076188225572))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 152 154 true 81 1478972161165421680001044))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 153 151 true 81 1831125814280770780397620))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 81 1826789320288707263627276))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 159 157 true 84 10275869466724347985002572))) (fork
    (finish (stop 161 158 true 85 19475570346091309145522220))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 153 149 true 81 1920037829224427203592220))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 159 156 true 84 10181827965436576690864188))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 76 75 false 80 0))
    (finish (stop 154 153 true 82 2964465559621419782897730))) (fork
    (finish (stop 159 156 true 84 10230478221342407244382242))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 154 160 true 80 1146713333303371380162578)) (fork
    (finish (stop 83 89 false 80 0))
    (finish (stop 155 162 true 80 1024827596056800330997138))))
    (finish (stop 81 80 false 80 0))) (fork
    (finish (stop 155 155 true 81 1952159545359594967531570))
    (finish (stop 80 79 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 155 157 true 82 3220383976906271473246218))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 154 155 true 81 1964504456873772408897610))) (fork
    (finish (stop 158 157 true 83 5525526725356000028655658))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 152 149 true 80 1104668465205674583785498))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 149 true 80 922438660777882983333946))
    (finish (stop 79 77 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 153 154 true 81 1484492429699063004259334))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 154 154 true 81 1832278195353422342914118))) (fork
    (finish (stop 154 153 true 81 2037937353401711212888102))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 81 1865404726866239062802454))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 151 true 80 1003494807159267359981622))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 159 160 true 84 10259704920625094084263950))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 156 153 true 82 2680313235716488483045422))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 152 149 true 80 1112014734907515321974814))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 149 true 80 1164358485932546898001982))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 76 74 false 80 0))
    (finish (stop 154 152 true 82 2770848533823764329136193))) (fork
    (finish (stop 151 149 true 80 1159352302003850672341025))
    (finish (stop 78 76 false 80 0)))) (fork (fork (fork
    (finish (stop 151 153 true 80 903401954547750770049041))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 150 true 80 1139548326722148675616817))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 156 160 true 81 2028774872072102359503881))
    (finish (stop 82 86 false 80 0)))
    (finish (stop 155 158 true 80 1114478489957236270432329))) (fork (fork
    (finish (stop 158 162 true 81 1449432371768917860810793))
    (finish (stop 159 163 true 81 1724693336747585671520425)))
    (finish (stop 83 86 false 80 0)))) (fork (fork (fork
    (finish (stop 155 159 true 81 1689552334858136206704665))
    (finish (stop 81 83 false 80 0)))
    (finish (stop 81 82 false 80 0))) (fork
    (finish (stop 156 156 true 81 1209965754811784550678585))
    (finish (stop 81 82 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 152 154 true 80 1158602253574005324475909))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 159 159 true 83 4901816409218691731816517))) (fork
    (finish (stop 153 153 true 80 1051048312884689450827813))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 152 154 true 80 1086670079169714496471061))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 154 true 81 1756323150169170960711733))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 80 1130200184079626951065613))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 153 true 80 77))) (fork
    (finish (stop 159 158 true 83 5251956302400287068389421))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 155 152 true 81 1933882200460964080386077))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 157 157 true 82 2525728198572311807262781))
    (finish (stop 80 78 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 78 77 false 80 0))
    (finish (stop 154 152 true 81 1351777405721435942420547))) (fork
    (finish (stop 156 156 true 81 1236311167952637898260515)) (fork (fork (fork
    (finish (stop 84 88 false 80 0))
    (finish (stop 157 163 true 81 1646113270002235692835427)))
    (finish (stop 83 87 false 80 0)))
    (finish (stop 82 82 false 80 0))))) (fork (fork (fork
    (finish (stop 162 162 true 85 19348500819435724210176019))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 157 156 true 82 2946330626771510854942771))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 156 158 true 82 2748770431666244732928011))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 155 156 true 81 1511157274518286468382795))) (fork
    (finish (stop 157 156 true 82 2870144215771065266208811))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 153 150 true 80 878123993475052981977115))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 155 true 81 1848788031299392391610427))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 156 157 true 82 3272607121745241560586247))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 155 155 true 81 1624494070107157953511495))) (fork
    (finish (stop 155 154 true 81 1209600536613863777370151))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 154 155 true 81 1501741798457102240317463))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 154 true 81 1782552690859729032839223))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 80 984619690651633577361423))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 79))) (fork
    (finish (stop 155 153 true 81 1611673119105168195977263))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 155 152 true 81 1463932006663071931039775))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 159 158 true 83 5687500132806128954245183))
    (finish (stop 80 78 false 80 0))))))))).

Theorem result : confirms 862346668373792835760212 0 data=true.
Proof. vm_compute;reflexivity. Qed.
