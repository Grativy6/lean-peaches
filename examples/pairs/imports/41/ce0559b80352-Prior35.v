(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 91 91 86 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 147 143 true 80 1042462401093474180923456))) (fork
    (finish (stop 156 152 true 84 9929876946481151305842720))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 152 153 true 82 3246591042665065862922256))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 151 147 true 81 1445314332714155900928048))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 151 150 true 81 1724957241939005027700744))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 152 152 true 81 1586715138244200791801928))) (fork
    (finish (stop 150 147 true 80 1006355162733553603575848))
    (finish (stop 77 75 false 80 0)))) (fork (fork
    (finish (stop 150 146 true 80 945382478273542197608472))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 152 151 true 81 1281130987605146787119160))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 152 154 true 81 1726219912543316703184644))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 155 153 true 82 2658692329855610255310916))) (fork
    (finish (stop 151 149 true 80 973152342359631927967780))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 158 159 true 84 9957754416485507126001684))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 149 true 80 906347047107709068378164))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 156 158 true 83 5494900170656857475579916))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 151 148 true 80 989987804248691791888428))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 151 147 true 80 1096888752333986203697180))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 147 true 80 921525546946234360528956))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 75 73 false 80 0))
    (finish (stop 153 149 true 82 2978632659070028718538818))) (fork
    (finish (stop 154 152 true 82 2598415536908511639240738))
    (finish (stop 77 74 false 80 0)))) (fork (fork (fork
    (finish (stop 158 159 true 84 10139947130327323785560082))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 159 156 true 84 9990593262777006936817714))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 158 true 81 1625920880797186582910986))
    (finish (stop 80 82 false 80 0)))
    (finish (stop 153 152 true 80 868915432848014719320138))) (fork
    (finish (stop 157 156 true 82 2440110425142509707460650))
    (finish (stop 80 80 false 80 0)))) (fork (fork (fork
    (finish (stop 159 164 true 82 2502375208567557505155098)) (fork (fork (fork
    (finish (stop 86 92 false 80 0))
    (finish (stop 156 168 true 80 1061710556660267322494106)))
    (finish (stop 85 89 false 80 0)))
    (finish (stop 84 88 false 80 0))))
    (finish (stop 82 84 false 80 0))) (fork
    (finish (stop 156 157 true 81 1914989937015422151819322))
    (finish (stop 81 80 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 153 154 true 81 1219053499757025262050822))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 152 true 80 1199481086648889884278854))) (fork
    (finish (stop 154 153 true 81 1765311697805637616402470))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 81 1451556466487505708908566))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 151 true 80 921976915715287941120054))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 159 160 true 84 10106660050844812364349454))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 154 152 true 81 1975179236613637172887598))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 152 149 true 80 1130552319449146452869150))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 152 true 82 2487358970898995939901502))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 75 73 false 80 0))
    (finish (stop 159 155 true 85 19573028479873961999466561))) (fork
    (finish (stop 150 147 true 80 922440923066762719658017))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 156 156 true 83 4924933454372595307642897))
    (finish (stop 78 76 false 80 0)))
    (finish (stop 78 75 false 80 0))) (fork
    (finish (stop 155 153 true 82 2584637596548526363377713))
    (finish (stop 78 75 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 155 157 true 82 2831899200204348344070153))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 150 true 80 1133367955888714851287113))) (fork
    (finish (stop 154 153 true 81 1886011885536261257035817))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 163 164 true 86 39129693843317566912593945))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 154 true 82 2635887542494486822125625))
    (finish (stop 79 77 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 81 84 false 80 0))
    (finish (stop 159 161 true 82 3087247088176030558453829))) (fork (fork
    (finish (stop 161 168 true 81 1397372914030771676643365)) (fork
    (finish (stop 163 171 true 81 1724693336747585671520421))
    (finish (stop 161 170 true 80 884328338189035651475365))))
    (finish (stop 85 91 false 80 0)))) (fork (fork (fork
    (finish (stop 158 162 true 82 2781935660611418003079189))
    (finish (stop 82 83 false 80 0)))
    (finish (stop 82 82 false 80 0))) (fork
    (finish (stop 161 162 true 83 5061560673268592059351093))
    (finish (stop 82 82 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 159 162 true 83 5245777853050730084204557))
    (finish (stop 81 84 false 80 0)))
    (finish (stop 158 159 true 82 3022314549036572936765517))) (fork
    (finish (stop 158 158 true 82 2559467124316665574064173))
    (finish (stop 81 82 false 80 0)))) (fork (fork
    (finish (stop 156 153 true 81 1549698047005065020964893))
    (finish (stop 81 81 false 80 0))) (fork
    (finish (stop 164 162 true 85 20148087279627783561543741))
    (finish (stop 81 81 false 80 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 79 81 false 80 0)) (fork
    (finish (stop 81 83 false 80 0))
    (finish (stop 155 160 true 81 1467536708955288701773187))))
    (finish (stop 153 153 true 80 927945013883885284491331))) (fork
    (finish (stop 153 152 true 80 885116978664912631889955))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 156 158 true 82 2558173624187923623575571))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 155 true 81 1289624416214397352935475))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 80 1005362840021841544380427))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 157 157 true 82 3022314549036572936765515))) (fork
    (finish (stop 155 155 true 81 1632055200394772228341803))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 153 150 true 80 1064294439047063878500379))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 155 true 81 1842202543665078081683515))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 152 154 true 80 1121413368761026521901063))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 153 true 80 1095589024025757689577543))) (fork
    (finish (stop 153 152 true 80 878711945833336662917159))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 162 162 true 85 20169520956815694752645143))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 159 158 true 83 5282116790885297061625911))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 80 998902419010259105873935))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 79))) (fork
    (finish (stop 157 154 true 82 3075896706567565343719471))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 157 153 true 82 3210760947176961285816351))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 152 true 81 1239030905942923162943551))
    (finish (stop 80 78 false 80 0))))))))).

Theorem result : confirms 862346668373792835760210 0 data=true.
Proof. vm_compute;reflexivity. Qed.
