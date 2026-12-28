(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 94 94 89 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 151 146 true 82 3097872412762487260184640))) (fork
    (finish (stop 148 145 true 80 1050331186697364129710112))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 152 153 true 82 2705853321142164538785808))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 151 147 true 81 1649247605559441246650416))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 151 150 true 81 1325404007865165958033416))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 150 148 true 80 72))) (fork
    (finish (stop 150 147 true 80 871920944100220415770664))
    (finish (stop 77 75 false 80 0)))) (fork (fork
    (finish (stop 150 146 true 80 1208060432719317139718168))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 150 146 true 80 970151164324532738588728))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 156 158 true 83 5057239405361132593824004))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 150 true 80 906694364710971881029700))) (fork
    (finish (stop 151 149 true 80 984549989698085675073572))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 150 152 true 80 1128914229191347242270740))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 167 164 true 88 155538758618614207157895220))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 150 151 true 80 1049720642861951431671820))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 157 155 true 83 5684927147244543734186028))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 153 149 true 81 1738627679610721018052636))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 153 149 true 81 1903113692596467021119548))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 75 73 false 80 0))
    (finish (stop 153 149 true 82 2493409502955172672831554))) (fork
    (finish (stop 152 149 true 81 1679801452093626902380578))
    (finish (stop 77 74 false 80 0)))) (fork (fork (fork
    (finish (stop 150 152 true 80 899184197534996757479442))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 149 true 80 1009757706455872748650546))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 160 162 true 84 10485473529785017394964490))
    (finish (stop 80 82 false 80 0)))
    (finish (stop 153 152 true 80 74))) (fork
    (finish (stop 155 155 true 81 1419209761204592988651562))
    (finish (stop 80 80 false 80 0)))) (fork (fork (fork (fork (fork
    (finish (stop 157 166 true 81 1807512265299423119015962))
    (finish (stop 158 168 true 81 1322439677911323094283802)))
    (finish (stop 84 89 false 80 0)))
    (finish (stop 83 86 false 80 0)))
    (finish (stop 82 84 false 80 0))) (fork
    (finish (stop 162 163 true 84 10475905959459654362726458))
    (finish (stop 81 80 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 153 154 true 81 1914430220846629557932550))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 154 154 true 81 1813388729421943762059334))) (fork
    (finish (stop 156 154 true 82 2577965606457576915992614))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 151 153 true 80 906670941589856252330006))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 153 true 81 1448917960013590441230390))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 151 152 true 80 1012912967589212685729806))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 152 150 true 80 931381488394300108570670))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 154 151 true 81 1586869046463160458936350))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 162 160 true 85 19616710369840506217693246))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 75 73 false 80 0))
    (finish (stop 151 148 true 81 1888946593147858085478465))) (fork
    (finish (stop 154 151 true 82 2428875061069518951415841))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 152 152 true 81 1814435843613781109243921))
    (finish (stop 78 76 false 80 0)))
    (finish (stop 78 75 false 80 0))) (fork
    (finish (stop 153 152 true 81 1492341131692341106573361))
    (finish (stop 78 75 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 151 152 true 80 959995474710416265613321))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 150 true 80 73))) (fork
    (finish (stop 154 153 true 81 1238745919935313948442665))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 155 157 true 82 3142674327196570207911961))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 154 true 82 3036776796390361225232441))
    (finish (stop 79 77 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 81 84 false 80 0))
    (finish (stop 159 161 true 82 2493409502955172672831557))) (fork (fork
    (finish (stop 160 165 true 81 1475590338373528835850277))
    (finish (stop 161 167 true 81 1502658393128528596961189))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 92 102 false 80 0))
    (finish (stop 161 179 true 81 1724693336747585671520357)))
    (finish (stop 91 101 false 80 0)))
    (finish (stop 90 99 false 80 0)))
    (finish (stop 89 98 false 80 0)))
    (finish (stop 88 95 false 80 0)))
    (finish (stop 87 94 false 80 0)))
    (finish (stop 86 92 false 80 0))))) (fork (fork (fork
    (finish (stop 154 158 true 80 1103059303782991632793621))
    (finish (stop 82 83 false 80 0)))
    (finish (stop 82 82 false 80 0))) (fork
    (finish (stop 159 160 true 82 2491025261283645713285173))
    (finish (stop 82 82 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 157 161 true 82 2731765233492787856113677))
    (finish (stop 81 84 false 80 0)))
    (finish (stop 154 154 true 80 77))) (fork
    (finish (stop 162 161 true 84 10175175335746480239542317))
    (finish (stop 81 82 false 80 0)))) (fork (fork (fork
    (finish (stop 159 162 true 83 5256565127757589496463389))
    (finish (stop 81 82 false 80 0)))
    (finish (stop 81 81 false 80 0))) (fork
    (finish (stop 154 152 true 80 1003502877609799607910461))
    (finish (stop 81 81 false 80 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 79 81 false 80 0)) (fork (fork
    (finish (stop 82 84 false 80 0))
    (finish (stop 171 178 true 89 310301946692800578572299907)))
    (finish (stop 81 83 false 80 0))))
    (finish (stop 157 157 true 82 2568967366681086996250691))) (fork
    (finish (stop 155 155 true 81 1833813480227295769657379))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 152 154 true 80 875952780665127685849107))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 153 152 true 80 945663111566683308818483))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 80 923817617852687380348939))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 75))) (fork
    (finish (stop 157 156 true 82 2936044331335415255531563))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 153 150 true 80 962159349649385382215707))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 155 true 81 1886585409906423262871611))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 154 155 true 81 1268674665532523467462663))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 153 true 80 71))) (fork
    (finish (stop 155 154 true 81 1490371345097094636503079))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 156 157 true 82 2839366681799174943408151))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 154 true 81 1614901763188828986671159))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 80 865501041456604007366671))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 79))) (fork
    (finish (stop 157 154 true 82 3121271362274249496592431))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 155 152 true 81 1952750487122108594782239))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 152 true 81 1548936206381243630092351))
    (finish (stop 80 78 false 80 0))))))))).

Theorem result : confirms 862346668373792835760178 0 data=true.
Proof. vm_compute;reflexivity. Qed.
