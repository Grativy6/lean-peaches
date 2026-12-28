(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 91 91 86 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 155 150 true 84 10506084832764243189170240))) (fork
    (finish (stop 154 150 true 83 5085135003227803921416224))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 152 153 true 82 2520372961641016998232080))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 149 146 true 80 1126564286866852950310960))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 157 157 true 84 10036101570546988334673928))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 150 148 true 80 1133367955888714851287112))) (fork
    (finish (stop 152 151 true 81 1287467362038957190676520))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 82 2552572829934343740719128))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 150 146 true 80 995898207365412845256760))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 77 77 false 80 0)) (fork (fork (fork
    (finish (stop 153 158 true 81 1411249708615075536830532))
    (finish (stop 152 158 true 80 1055978913999206496690756)))
    (finish (stop 80 84 false 80 0)))
    (finish (stop 79 80 false 80 0)))) (fork
    (finish (stop 155 152 true 82 3168198727190505907552292))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 152 154 true 81 1238571592032732573597716))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 161 158 true 85 19767318127283164491546676))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 154 true 82 2494522686050961579802636))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 153 151 true 81 1813388729421943762059340))) (fork
    (finish (stop 155 151 true 82 3022808147214907440365612))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 153 149 true 81 1305505490540966333906972))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 147 true 80 1087214202216293553143868))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 75 73 false 80 0))
    (finish (stop 151 148 true 81 1259691259305477860753474))) (fork
    (finish (stop 150 148 true 80 884517508555645164453922))
    (finish (stop 77 74 false 80 0)))) (fork (fork (fork
    (finish (stop 152 153 true 81 1472028114580192233521170))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 153 150 true 81 1852964696615413553823794))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 158 true 81 1809650933074923075725322))
    (finish (stop 80 82 false 80 0)))
    (finish (stop 157 157 true 82 2757862025995872804798538))) (fork
    (finish (stop 153 151 true 80 1068100483710718150967338))
    (finish (stop 80 80 false 80 0)))) (fork (fork (fork
    (finish (stop 156 161 true 81 1950899343029077048033306))
    (finish (stop 82 85 false 80 0))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 89 95 false 80 0))
    (finish (stop 158 175 true 81 1234511465724552447139930)))
    (finish (stop 88 94 false 80 0)))
    (finish (stop 87 92 false 80 0)))
    (finish (stop 86 91 false 80 0)))
    (finish (stop 85 88 false 80 0)))
    (finish (stop 84 87 false 80 0)))
    (finish (stop 83 85 false 80 0)))) (fork
    (finish (stop 154 156 true 80 1062441377846806232170554))
    (finish (stop 81 80 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 78 80 false 80 0)) (fork (fork
    (finish (stop 81 83 false 80 0))
    (finish (stop 152 158 true 80 1173823522714872526332550)))
    (finish (stop 80 82 false 80 0))))
    (finish (stop 152 152 true 80 1187675170441715771244614))) (fork
    (finish (stop 152 151 true 80 1129741375880529719590950))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 157 157 true 83 5093239194610026697195542))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 151 true 80 959989962701274330693686))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 153 true 81 1510056823650717075570702))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 158 157 true 83 5551669083746490346635310))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 156 152 true 82 3178224515111352914673694))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 151 true 81 1690533413891038148296766))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 74 71 false 80 0))
    (finish (stop 150 146 true 81 1628035844969310187421761))) (fork
    (finish (stop 149 146 true 80 978684664810704583262241))
    (finish (stop 76 72 false 80 0)))) (fork (fork (fork
    (finish (stop 149 150 true 80 924453776124495285714961))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 152 148 true 81 1927571273999237662113841))
    (finish (stop 77 74 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 151 true 81 1265433654484785039454217))
    (finish (stop 78 78 false 80 0)))
    (finish (stop 153 153 true 81 1435599410792372144963657))) (fork
    (finish (stop 151 148 true 80 967028610305840891559977))
    (finish (stop 78 76 false 80 0)))) (fork (fork (fork
    (finish (stop 154 155 true 82 2470528061325503805521945))
    (finish (stop 78 76 false 80 0)))
    (finish (stop 78 75 false 80 0))) (fork
    (finish (stop 151 147 true 80 1079185256858211470803001))
    (finish (stop 78 75 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 78 78 false 80 0)) (fork
    (finish (stop 154 155 true 81 1277990429426597735956549))
    (finish (stop 153 155 true 80 1030525962243121249423045)))) (fork
    (finish (stop 156 153 true 82 2930824669030350791376933))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 155 156 true 82 3098042896727724718555157))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 150 true 80 978444957369501225058357))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 154 true 81 1623496942426436351852557))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 164 161 true 86 39290089137475448177950797))) (fork
    (finish (stop 152 149 true 80 1192836791855066300547117))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 152 148 true 80 1082085078554610319228957))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 150 true 81 1303778977641643689115709))
    (finish (stop 79 77 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 76 74 false 80 0))
    (finish (stop 156 153 true 83 5594823690579812166926403))) (fork
    (finish (stop 153 150 true 81 1389199066405554366709795))
    (finish (stop 78 75 false 80 0)))) (fork (fork (fork
    (finish (stop 157 158 true 83 5077873066735224407195667))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 151 true 81 1966797626753634682273843))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 80 962419876271538918076427))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 155 156 true 81 2040062320599686732316747))) (fork
    (finish (stop 153 151 true 80 944840975127029057847339))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 156 158 true 82 2704665999965532012412955))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 155 true 81 1626979768871090315591739))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 80 81 false 80 0))
    (finish (stop 158 157 true 82 2870018229964026878623815))) (fork
    (finish (stop 163 163 true 84 10055312075402861919338535))
    (finish (stop 82 82 false 80 0)))) (fork (fork (fork
    (finish (stop 159 166 true 81 1270796022907572255457303))
    (finish (stop 85 88 false 80 0))) (fork
    (finish (stop 86 88 false 80 0))
    (finish (stop 161 167 true 81 1779163108981588638248663)))) (fork
    (finish (stop 157 159 true 80 1022178409048179208093751))
    (finish (stop 84 85 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 164 170 true 83 5037455248535203067651087))
    (finish (stop 86 91 false 80 0)))
    (finish (stop 161 166 true 81 1567825672312722210947151))) (fork (fork
    (finish (stop 166 171 true 83 5348364593359074424258607))
    (finish (stop 163 170 true 81 1724693336747585671520431)))
    (finish (stop 87 93 false 80 0)))) (fork (fork (fork
    (finish (stop 166 171 true 84 9826536884431065465225247))
    (finish (stop 86 89 false 80 0)))
    (finish (stop 86 88 false 80 0))) (fork
    (finish (stop 160 165 true 80 1120960791116888267554879)) (fork
    (finish (stop 88 93 false 80 0))
    (finish (stop 161 168 true 80 1208925819614629174706175)))))))))).

Theorem result : confirms 862346668373792835760215 0 data=true.
Proof. vm_compute;reflexivity. Qed.
