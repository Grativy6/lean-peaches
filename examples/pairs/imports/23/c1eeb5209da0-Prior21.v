(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 92 92 89 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 151 146 true 82 2888907695895505459478592))) (fork
    (finish (stop 152 149 true 82 3246774879115789387956256))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 150 150 true 81 1432665949518420263305232))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 149 146 true 80 910667458316636642082864))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 149 149 true 80 1041371280189775589326856))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 150 148 true 80 72))) (fork
    (finish (stop 152 151 true 81 1460451405698927616327720))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 151 147 true 81 1860039115123629427261464))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 154 152 true 82 2971885762425069450035256))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 77 77 false 80 0)) (fork
    (finish (stop 153 154 true 81 1241392089184357985550404))
    (finish (stop 158 159 true 83 4863940053517019445005252)))) (fork
    (finish (stop 153 151 true 81 1592304569251979440685092))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 154 155 true 82 2721589428797487068479508))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 153 151 true 81 1956956640071081571385396))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 158 159 true 84 10043807856153945594003468))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 153 150 true 81 1990041228536900447371308))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 151 147 true 80 1149527310624439601725468))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 147 true 80 1070685919526249794895932))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 76 75 false 80 0))
    (finish (stop 152 150 true 81 1467475384551742250156098))) (fork
    (finish (stop 153 150 true 81 1950275754703189631303714))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 159 162 true 83 5233984616349835939807250))
    (finish (stop 81 81 false 80 0))) (fork (fork
    (finish (stop 154 161 true 80 82))
    (finish (stop 155 161 true 80 1052859455315841101115218)))
    (finish (stop 82 88 false 80 0)))) (fork
    (finish (stop 153 152 true 80 910007924165606742425650))
    (finish (stop 80 79 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 153 true 81 1544776594810233280299018))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 74))) (fork
    (finish (stop 154 154 true 81 1531090037443304768929834))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 150 true 81 1240171404122382139392026))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 154 true 81 1715519528738877735960634))
    (finish (stop 79 77 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 161 161 true 85 19493415680666401517834246))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 152 true 80 70))) (fork
    (finish (stop 156 154 true 82 2959250161059170357346342))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 81 1667488503633720469618710))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 154 true 82 2854065255104781937016886))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 151 152 true 80 1092889982558380380651534))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 152 150 true 80 934720215652502576562222))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 157 153 true 83 5045390601745476945444894))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 158 157 true 83 5564423456346338825863230))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 76 74 false 80 0))
    (finish (stop 160 156 true 85 20201103222095624812888129))) (fork
    (finish (stop 153 152 true 81 1703574145582085626134561))
    (finish (stop 78 76 false 80 0)))) (fork (fork (fork
    (finish (stop 159 160 true 84 9907723268110947572514833))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 158 156 true 83 5473982691047041300168753))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 158 164 true 81 1702648139887991984149513)) (fork (fork (fork (fork (fork (fork
    (finish (stop 90 102 false 80 0))
    (finish (stop 159 177 true 81 1724693336747585671520393)))
    (finish (stop 89 101 false 80 0)))
    (finish (stop 88 96 false 80 0)))
    (finish (stop 87 95 false 80 0)))
    (finish (stop 86 93 false 80 0)))
    (finish (stop 85 92 false 80 0))))
    (finish (stop 156 159 true 80 73))) (fork
    (finish (stop 157 159 true 81 1616596947449929749495849))
    (finish (stop 82 84 false 80 0)))) (fork (fork (fork
    (finish (stop 159 162 true 83 5382769225126374621052953))
    (finish (stop 81 83 false 80 0)))
    (finish (stop 81 82 false 80 0))) (fork
    (finish (stop 154 155 true 80 914882413236689708253241))
    (finish (stop 81 82 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 154 156 true 81 2016139064214481983272965))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 154 true 80 69))) (fork
    (finish (stop 155 154 true 81 1499422085416915837124645))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 158 160 true 83 5275991472484085277917205))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 153 153 true 80 1189877826976267152392245))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 162 163 true 85 19470635921853684833058829))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 153 true 80 77))) (fork
    (finish (stop 155 153 true 81 1868562380248255423316013))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 155 152 true 81 1800457871269424273555485))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 169 167 true 88 155449531717529674056728637))
    (finish (stop 80 78 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 78 77 false 80 0))
    (finish (stop 152 151 true 80 893707856883080356692035))) (fork
    (finish (stop 160 159 true 83 5301961919106979949707299)) (fork
    (finish (stop 82 82 false 80 0))
    (finish (stop 155 158 true 80 1138055194095347422332899))))) (fork (fork (fork
    (finish (stop 170 170 true 89 309928304359683511755472915))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 153 152 true 80 1022997879532775916175411))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 80 957801219271936054984715))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 75))) (fork
    (finish (stop 157 156 true 82 2821729913901945064521771))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 160 161 true 84 10194381880025140432994331))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 167 165 true 87 77807942227793193396600891))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 154 155 true 81 2016623503427980073852935))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 153 true 80 71))) (fork
    (finish (stop 157 155 true 82 2587866561267369999597607))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 152 154 true 80 1158418778465536936247319))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 159 158 true 83 5539799358850945788149815))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 154 true 81 1445897516285843227017231))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 79))) (fork
    (finish (stop 159 158 true 83 4874452456817995305451567))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 162 162 true 85 19496637193567468150325279))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 153 150 true 80 991106665592266789224511))
    (finish (stop 80 78 false 80 0))))))))).

Theorem result : confirms 862346668373792835760196 0 data=true.
Proof. vm_compute;reflexivity. Qed.
