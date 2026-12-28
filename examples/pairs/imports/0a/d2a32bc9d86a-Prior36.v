(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 91 91 87 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 147 143 true 80 966904537367559857504320))) (fork
    (finish (stop 148 145 true 80 1188502734925909893054496))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 150 150 true 81 1969602181328780427001872))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 153 150 true 82 3230007278231999469322288))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 149 149 true 80 1179372210961476077047816))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 150 148 true 80 982252228436886204448840))) (fork
    (finish (stop 152 151 true 81 1564656217737142183395368))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 82 3095464340678177529528344))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 152 151 true 81 1986645161448242298224696))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 156 158 true 83 4923932146813441185915652))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 153 152 true 81 1884224226664988440264772))) (fork
    (finish (stop 157 155 true 83 5586455176705939976749092))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 152 154 true 81 1492279032319813074550804))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 149 true 80 1109426099693672915271732))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 81 1578445953317199118401548))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 155 151 true 82 3205804480659797919662124))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 155 150 true 82 2701072977105811689963548))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 153 149 true 81 1827924763752026888732732))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 75 73 false 80 0))
    (finish (stop 149 146 true 80 995238736264777728786498))) (fork
    (finish (stop 156 153 true 83 5324078143458715612741666))
    (finish (stop 77 74 false 80 0)))) (fork (fork (fork
    (finish (stop 158 159 true 84 10199962200932700635791378))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 149 true 80 961282955161491654836274))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 159 162 true 83 5692932754528371334497290))
    (finish (stop 81 83 false 80 0)))
    (finish (stop 154 157 true 80 887804898779493300174922))) (fork (fork
    (finish (stop 157 160 true 81 1717912802148559945203754))
    (finish (stop 158 162 true 81 1955519602098508627189418)))
    (finish (stop 82 85 false 80 0)))) (fork (fork (fork
    (finish (stop 154 158 true 81 1916131161862000498180122))
    (finish (stop 80 80 false 80 0)))
    (finish (stop 80 79 false 80 0))) (fork
    (finish (stop 155 155 true 81 1548269817751580872540218))
    (finish (stop 80 79 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 157 157 true 83 5628801556647705984049670))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 154 154 true 81 1671717734935854405648454))) (fork
    (finish (stop 152 151 true 80 953695405874455875944486))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 157 157 true 83 5551100752120163227140118))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 158 157 true 83 5168584575101394715934774))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 151 152 true 80 877609752208429015498766))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 152 150 true 80 1203674562776420113711150))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 159 160 true 84 9891476758394554460143646))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 152 true 82 3085033478887185412259902))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 74 71 false 80 0))
    (finish (stop 148 144 true 80 1004683469230517019213889))) (fork
    (finish (stop 151 147 true 81 1610615538344802044084257))
    (finish (stop 76 72 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 82 2974414195610276760387601))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 152 148 true 81 1530124031226569981689905))
    (finish (stop 77 74 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 151 true 81 1321297339814169216421897))
    (finish (stop 78 78 false 80 0)))
    (finish (stop 155 154 true 82 3097872412762487260184649))) (fork
    (finish (stop 153 152 true 81 1608008311495511362240553))
    (finish (stop 78 76 false 80 0)))) (fork (fork (fork
    (finish (stop 154 155 true 82 3231627565943573555707929))
    (finish (stop 78 76 false 80 0)))
    (finish (stop 78 75 false 80 0))) (fork
    (finish (stop 155 153 true 82 3147037597404941642629177))
    (finish (stop 78 75 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 155 156 true 82 2943109471065222313943301))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 156 154 true 82 2554800267232478060609605))) (fork
    (finish (stop 152 150 true 80 1147482843961152564625445))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 155 156 true 82 2576898165007960072257557))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 152 true 81 1252646044221201570594869))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 155 155 true 82 2937840816083200672202765))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 150 true 80 77))) (fork
    (finish (stop 152 149 true 80 1130855431996552010268717))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 152 148 true 80 1197240923933489808539677))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 150 true 81 1906286532577145063997501))
    (finish (stop 79 77 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 76 74 false 80 0))
    (finish (stop 150 147 true 80 1155799196682345666052163))) (fork (fork
    (finish (stop 164 165 true 87 77596307314249402008207395))
    (finish (stop 78 76 false 80 0)))
    (finish (stop 78 75 false 80 0)))) (fork (fork (fork
    (finish (stop 151 153 true 80 907639074114047140954131))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 150 true 80 947862210257529067274291))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 154 true 81 1229042793106585068261387))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 982252228436886204448843))) (fork
    (finish (stop 155 155 true 81 1214373158501092459282475))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 153 150 true 80 1035120281761698933637147))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 163 162 true 85 19615497496417659814674491))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 82 84 false 80 0))
    (finish (stop 156 158 true 80 1016489385437691132248135))) (fork (fork
    (finish (stop 160 165 true 81 1756166728578385246683175))
    (finish (stop 161 166 true 81 1724693336747585671520423)))
    (finish (stop 85 88 false 80 0)))) (fork (fork (fork (fork (fork
    (finish (stop 159 172 true 80 894015464493674700472343))
    (finish (stop 162 173 true 81 1415849076346179563775511)))
    (finish (stop 88 98 false 80 0)))
    (finish (stop 87 96 false 80 0)))
    (finish (stop 86 88 false 80 0))) (fork
    (finish (stop 160 163 true 81 1684800709867764206010423))
    (finish (stop 85 87 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 162 166 true 83 5016763330741123768344591))
    (finish (stop 84 88 false 80 0)))
    (finish (stop 157 159 true 80 1057810092162800527867983))) (fork
    (finish (stop 157 158 true 80 993998957985913693536303))
    (finish (stop 84 86 false 80 0)))) (fork (fork (fork
    (finish (stop 163 169 true 83 5045119953807521538375711))
    (finish (stop 85 88 false 80 0)))
    (finish (stop 85 87 false 80 0))) (fork
    (finish (stop 159 164 true 80 908449111240983502127167)) (fork
    (finish (stop 87 92 false 80 0))
    (finish (stop 160 166 true 80 1208925819614629174706175)))))))))).

Theorem result : confirms 862346668373792835760211 0 data=true.
Proof. vm_compute;reflexivity. Qed.
