(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 89 89 85 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 149 145 true 81 1509976682897569057079360))) (fork
    (finish (stop 152 149 true 82 3009331047993926746112032))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 148 149 true 80 1094986132255289852821520))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 151 147 true 81 1834050722094762822729776))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 149 149 true 80 873039552930844308553736))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 150 148 true 80 72))) (fork
    (finish (stop 150 147 true 80 1095241444861872768548904))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 82 2921071995752668123365400))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 150 146 true 80 1115137961057871386902584))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 160 161 true 85 20026754877757969749488644))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 150 true 80 68))) (fork
    (finish (stop 157 155 true 83 5028515909461376904462372))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 154 155 true 82 3098049969829872142385172))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 149 true 80 866271495607575067492404))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 154 true 82 2440376552317912167481356))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 151 148 true 80 1167470769386735410348076))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 153 149 true 81 1409359131375447293558812))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 155 150 true 82 2740964808424354855518268))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 155 157 true 82 2518124999070505401789186))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 162 164 true 85 19645044568737724088975426))) (fork
    (finish (stop 154 154 true 81 1510302819677059671916578))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 155 157 true 82 3196161871605642133766162))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 151 true 80 1098493017123080223326258))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 151 152 true 80 1183623038457078435479562))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 74))) (fork
    (finish (stop 152 150 true 80 1032729802824627972472874))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 150 true 81 1365918180060493955203098))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 155 true 82 2969722881682427005108282))
    (finish (stop 79 77 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 159 160 true 84 10429984794315771051405318))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 152 true 80 70))) (fork
    (finish (stop 152 151 true 80 951161585431623478804518))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 151 153 true 80 1027979860185196403884054))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 153 true 81 1805494675879900680814646))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 151 152 true 80 1207078624836438451027982))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 152 150 true 80 949309680688564826800174))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 154 151 true 81 2011358611545722059751454))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 149 true 80 1161997302691112075395134))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 74 71 false 80 0))
    (finish (stop 152 147 true 82 2681123570649241070075969))) (fork
    (finish (stop 151 147 true 81 1385701613762565608833057))
    (finish (stop 76 72 false 80 0)))) (fork (fork (fork
    (finish (stop 159 158 true 85 19517061868918785783627793))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 150 147 true 80 1148697830717915320549425))
    (finish (stop 77 74 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 150 150 true 80 867265445386463491342345))
    (finish (stop 78 78 false 80 0)))
    (finish (stop 151 149 true 80 73))) (fork
    (finish (stop 153 152 true 81 1477088383751140379983913))
    (finish (stop 78 76 false 80 0)))) (fork (fork (fork
    (finish (stop 158 158 true 84 10047528174336574465507353))
    (finish (stop 78 76 false 80 0)))
    (finish (stop 78 75 false 80 0))) (fork
    (finish (stop 157 155 true 83 4897698173604236074418233))
    (finish (stop 78 75 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 155 156 true 82 2539522320951509627448325))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 69))) (fork
    (finish (stop 152 150 true 80 882629317830177084932133))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 155 true 81 1215332423893052699967509))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 153 true 82 3267740696717122424799285))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 154 true 81 1889759573901977581256717))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 150 true 80 77))) (fork
    (finish (stop 154 151 true 81 1256031774985764951031853))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 152 148 true 80 914770354409129247768605))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 148 true 80 1042536188069769019129917))
    (finish (stop 79 77 false 80 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 80 82 false 80 0)) (fork (fork (fork (fork (fork (fork
    (finish (stop 87 96 false 80 0))
    (finish (stop 156 171 true 81 1724693336747585671520387)))
    (finish (stop 86 93 false 80 0)))
    (finish (stop 85 92 false 80 0)))
    (finish (stop 84 90 false 80 0)))
    (finish (stop 83 89 false 80 0)))
    (finish (stop 82 84 false 80 0))))
    (finish (stop 158 158 true 82 2568967366681086996250691))) (fork
    (finish (stop 156 156 true 81 2058220306130891251384355))
    (finish (stop 81 81 false 80 0)))) (fork (fork (fork
    (finish (stop 159 162 true 83 5384062945302646691463187))
    (finish (stop 81 81 false 80 0)))
    (finish (stop 81 80 false 80 0))) (fork
    (finish (stop 154 153 true 80 1122942483039322342686771))
    (finish (stop 81 80 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 155 159 true 81 1964424290650988512641035))
    (finish (stop 81 83 false 80 0)))
    (finish (stop 154 153 true 80 75))) (fork
    (finish (stop 164 163 true 85 19433774896211392674660395))
    (finish (stop 81 81 false 80 0)))) (fork (fork (fork
    (finish (stop 163 166 true 85 19707301567032684514902043))
    (finish (stop 81 81 false 80 0)))
    (finish (stop 81 80 false 80 0))) (fork
    (finish (stop 156 156 true 81 2007457700449405099835451))
    (finish (stop 81 80 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 158 160 true 82 2698341240616864637961223))
    (finish (stop 82 84 false 80 0)))
    (finish (stop 155 157 true 80 71))) (fork
    (finish (stop 155 156 true 80 1085274617503418089996327))
    (finish (stop 82 82 false 80 0)))) (fork (fork (fork
    (finish (stop 154 157 true 80 1162797930048306005671959))
    (finish (stop 82 82 false 80 0)))
    (finish (stop 82 81 false 80 0))) (fork
    (finish (stop 159 160 true 82 2559260055842673496424503))
    (finish (stop 82 81 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 157 160 true 81 1455420414729016994562063))
    (finish (stop 83 87 false 80 0)))
    (finish (stop 156 157 true 80 79))) (fork
    (finish (stop 160 161 true 82 3043723036428576747421743))
    (finish (stop 83 85 false 80 0)))) (fork (fork
    (finish (stop 157 157 true 80 927535910221806322057247))
    (finish (stop 84 85 false 80 0))) (fork
    (finish (stop 158 158 true 80 950367031305479244480575)) (fork
    (finish (stop 86 88 false 80 0))
    (finish (stop 159 165 true 80 1208925819614629174706175)))))))))).

Theorem result : confirms 862346668373792835760193 0 data=true.
Proof. vm_compute;reflexivity. Qed.
