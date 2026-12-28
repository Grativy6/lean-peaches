(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 87 87 86 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 147 143 true 80 872457207710166953230400))) (fork
    (finish (stop 148 145 true 80 997384992980671555174432))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 148 149 true 80 976056216418923377066000))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 155 151 true 83 5684202570137370512850992))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 149 149 true 80 1073692883127629369880584))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 152 152 true 81 1435599410792372144963656))) (fork
    (finish (stop 152 151 true 81 2018242072928848994893864))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 151 147 true 81 1882838790662037765619736))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 158 155 true 84 10298277649087886662828088))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 77 77 false 80 0)) (fork
    (finish (stop 151 152 true 80 962772466695048917942340))
    (finish (stop 154 155 true 81 1843104739729962892559812)))) (fork
    (finish (stop 153 151 true 81 1811970743128031315886116))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 150 152 true 80 1091752739253772959612948))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 159 156 true 84 9770522750293722785644596))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 150 151 true 80 1082260306092979183058956))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 155 152 true 82 3022314549036572936765516))) (fork
    (finish (stop 155 151 true 82 3121768840866612933296172))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 155 150 true 82 2908560437552726537142300))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 147 true 80 1001990244595755424677948))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 76 75 false 80 0))
    (finish (stop 156 154 true 83 5297314602159024518463554))) (fork
    (finish (stop 153 150 true 81 1790635112840770204205090))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 162 166 true 85 19504877519108140236800018))
    (finish (stop 80 80 false 80 0)))
    (finish (stop 80 79 false 80 0))) (fork (fork
    (finish (stop 158 161 true 82 2550094718316516923670578))
    (finish (stop 159 161 true 82 3018838005961311374379954)))
    (finish (stop 81 80 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 151 152 true 80 895343171311243559591946))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 160 159 true 84 10124753739272519338164298))) (fork
    (finish (stop 162 161 true 85 19442061047703324676063274))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 150 true 81 1286004961758658686877722))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 155 true 82 2877516831429989811355706))
    (finish (stop 79 77 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 155 156 true 82 2656386339186706986187782))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 154 154 true 81 1341152081134979240689734))) (fork
    (finish (stop 154 153 true 81 1767787761861437079683110))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 155 156 true 82 3260341235144018710495254))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 154 true 82 2993684049312671105810486))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 161 161 true 85 20144356388355166838718478))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 152 150 true 80 1069702776972195374563374))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 163 163 true 86 39506414280663922552864798))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 151 true 81 1499056210405933002522686))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 74 71 false 80 0))
    (finish (stop 150 146 true 81 1741372640558181672550465))) (fork
    (finish (stop 149 146 true 80 948210162133590693904417))
    (finish (stop 76 72 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 82 2561330489768279979065361))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 158 154 true 84 9786671334499182937374769))
    (finish (stop 77 74 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 150 150 true 80 908819642657385713856521))
    (finish (stop 78 78 false 80 0)))
    (finish (stop 151 149 true 80 1133367955888714851287113))) (fork
    (finish (stop 155 153 true 82 2718762895462533745868841))
    (finish (stop 78 76 false 80 0)))) (fork (fork
    (finish (stop 151 147 true 80 910631591397247523225625))
    (finish (stop 78 75 false 80 0))) (fork
    (finish (stop 151 147 true 80 967711582420784650387513))
    (finish (stop 78 75 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 78 78 false 80 0)) (fork (fork (fork
    (finish (stop 158 163 true 83 5668758240827240049803333))
    (finish (stop 157 163 true 82 2455236971830782450880069)))
    (finish (stop 81 85 false 80 0)))
    (finish (stop 80 81 false 80 0)))) (fork
    (finish (stop 154 152 true 81 1785286172071498308648997))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 151 153 true 80 980145240965837951598613))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 153 true 82 2978797418758796440764469))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 151 152 true 80 1100253082647323889598477))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 154 152 true 81 1813388729421943762059341))) (fork
    (finish (stop 154 151 true 81 1931567245046584535154733))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 154 150 true 81 1245080534598126986592285))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 148 true 80 1116138696923870130077757))
    (finish (stop 79 77 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 77 76 false 80 0))
    (finish (stop 153 151 true 81 1958601498770185352380483))) (fork
    (finish (stop 156 154 true 82 2925121352496853203025955))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 152 154 true 80 966732409054481974558739))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 157 156 true 82 2931548596822581497036851))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 155 161 true 80 878714866656059677563915))
    (finish (stop 83 88 false 80 0)))
    (finish (stop 156 159 true 80 1076699558094279108722763))) (fork (fork
    (finish (stop 159 164 true 81 1582033498949656481103915))
    (finish (stop 160 164 true 81 1724693336747585671520427)))
    (finish (stop 84 87 false 80 0)))) (fork (fork (fork
    (finish (stop 156 160 true 81 1425479214395981847068699))
    (finish (stop 82 82 false 80 0)))
    (finish (stop 82 81 false 80 0))) (fork
    (finish (stop 159 160 true 82 2824669215501821159669819))
    (finish (stop 82 81 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 156 159 true 81 1489508563616515740550919))
    (finish (stop 82 84 false 80 0)))
    (finish (stop 159 161 true 82 3074260580348139034116167))) (fork
    (finish (stop 157 157 true 81 1581619855532859615871015))
    (finish (stop 82 82 false 80 0)))) (fork (fork (fork
    (finish (stop 158 160 true 82 3002373431546573592985623))
    (finish (stop 82 82 false 80 0)))
    (finish (stop 82 81 false 80 0))) (fork
    (finish (stop 159 160 true 82 2877902195442904649957431))
    (finish (stop 82 81 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 155 159 true 80 863130684802678071197711))
    (finish (stop 83 87 false 80 0)))
    (finish (stop 158 158 true 81 1813388729421943762059343))) (fork
    (finish (stop 162 162 true 83 5423724055777484428279855))
    (finish (stop 83 85 false 80 0)))) (fork (fork
    (finish (stop 157 157 true 80 1033224060399425891074079))
    (finish (stop 84 85 false 80 0))) (fork
    (finish (stop 160 163 true 81 1241198398371584035258431)) (fork
    (finish (stop 86 88 false 80 0))
    (finish (stop 159 165 true 80 1208925819614629174706175)))))))))).

Theorem result : confirms 862346668373792835760213 0 data=true.
Proof. vm_compute;reflexivity. Qed.
