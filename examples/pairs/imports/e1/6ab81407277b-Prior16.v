(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 99 99 86 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 155 150 true 84 9746964420642947721068608))) (fork
    (finish (stop 150 146 true 81 2043030247126760589099040))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 150 150 true 81 1883820870718139753562128))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 149 146 true 80 1091937915275451782135856))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 154 true 82 2832230943903320267077640))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 150 148 true 80 72))) (fork
    (finish (stop 150 147 true 80 937883813340747673894952))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 151 147 true 81 2000198810563442575933464))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 152 151 true 81 1248857832387439623143480))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 77 77 false 80 0)) (fork
    (finish (stop 153 154 true 81 1851167661284900923768900))
    (finish (stop 154 155 true 81 1306783545937845750362052)))) (fork
    (finish (stop 157 155 true 83 5055055285907108353015844))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 154 155 true 82 3066338252861148946759700))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 155 152 true 82 2705624755903603912212532))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 158 159 true 84 10070850718258873093275660))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 151 148 true 80 1028294430127968604913708))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 151 147 true 80 909451539160798991482908))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 147 true 80 895879960997759656394812))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 75 73 false 80 0))
    (finish (stop 151 148 true 81 1888946593147858085478466))) (fork
    (finish (stop 156 153 true 83 5438093279096377213714466))
    (finish (stop 77 74 false 80 0)))) (fork (fork (fork
    (finish (stop 152 153 true 81 1403544303905427604635666))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 149 true 80 1026170345714684887302194))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 156 159 true 82 3164950335645238893902858))
    (finish (stop 80 82 false 80 0)))
    (finish (stop 153 152 true 80 74))) (fork
    (finish (stop 153 151 true 80 1062099960605568112001066))
    (finish (stop 80 80 false 80 0)))) (fork (fork (fork
    (finish (stop 159 162 true 83 5517277117367082029154330))
    (finish (stop 81 81 false 80 0)))
    (finish (stop 81 80 false 80 0))) (fork (fork
    (finish (stop 159 162 true 82 2471569963094984303312954))
    (finish (stop 160 163 true 82 2968297901372929856814522)))
    (finish (stop 82 84 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 78 80 false 80 0)) (fork
    (finish (stop 80 82 false 80 0))
    (finish (stop 158 162 true 83 5459404976644449512339334))))
    (finish (stop 154 154 true 81 1662273001970115115221062))) (fork
    (finish (stop 152 151 true 80 884381053546057890267174))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 81 1443640840391429432803350))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 151 true 80 1006837162629919628329014))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 153 true 81 1349437129521048051220494))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 154 152 true 81 1302848930979083595022382))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 156 152 true 82 3029221672190105360531486))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 152 true 82 2855270058077096092106814))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 74 71 false 80 0))
    (finish (stop 152 147 true 82 2493409502955172672831553))) (fork
    (finish (stop 149 146 true 80 1132710757084576868204577))
    (finish (stop 76 72 false 80 0)))) (fork (fork (fork
    (finish (stop 159 158 true 85 20015456858218051167846417))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 162 159 true 86 39138995761388570170884145))
    (finish (stop 77 74 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 155 true 82 2957659618276553500022793))
    (finish (stop 78 78 false 80 0)))
    (finish (stop 151 149 true 80 73))) (fork
    (finish (stop 151 148 true 80 1062525290225681259561001))
    (finish (stop 78 76 false 80 0)))) (fork (fork (fork
    (finish (stop 156 156 true 83 4886986576909109024522265))
    (finish (stop 78 76 false 80 0)))
    (finish (stop 78 75 false 80 0))) (fork
    (finish (stop 151 147 true 80 1043515594887932535636025))
    (finish (stop 78 75 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 78 78 false 80 0)) (fork (fork
    (finish (stop 152 155 true 80 1038920626231321947013189))
    (finish (stop 155 158 true 81 1764319610904735246764869)))
    (finish (stop 80 81 false 80 0)))) (fork
    (finish (stop 154 152 true 81 1856392426883850390470693))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 151 153 true 80 965430422006199549427733))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 153 true 82 2755827605929001475899445))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 154 true 81 1761179166778573340327949))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 150 true 80 77))) (fork
    (finish (stop 154 151 true 81 2021224875817872652238893))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 154 150 true 81 1423378845266026914906141))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 151 true 82 2655376527608360963407933))
    (finish (stop 79 77 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 76 74 false 80 0))
    (finish (stop 162 157 true 86 38761184091394047914016835))) (fork
    (finish (stop 153 150 true 81 1821248772284963973234723))
    (finish (stop 78 75 false 80 0)))) (fork (fork (fork
    (finish (stop 155 157 true 82 3058805260098330984185875))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 154 true 82 2517553818471463049494579))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 80 1133653828771382822164491))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 75))) (fork
    (finish (stop 161 159 true 84 9720891318299663850799147))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 160 161 true 84 10447414291237591740055579))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 155 true 81 1467140460854653961109563))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 80 81 false 80 0))
    (finish (stop 160 160 true 83 5213492597088088315920455))) (fork
    (finish (stop 157 157 true 81 1535330803013303612211239))
    (finish (stop 82 82 false 80 0)))) (fork (fork (fork
    (finish (stop 157 163 true 80 1129310535635521901953047))
    (finish (stop 85 88 false 80 0))) (fork
    (finish (stop 86 88 false 80 0))
    (finish (stop 163 169 true 82 3199432588810801266136791)))) (fork
    (finish (stop 159 162 true 81 1704839330042761338421303))
    (finish (stop 84 85 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 159 166 true 81 1635967129212080033207311))
    (finish (stop 85 90 false 80 0)))
    (finish (stop 158 160 true 80 79))) (fork
    (finish (stop 162 164 true 82 3131228967799983599255599))
    (finish (stop 85 88 false 80 0)))) (fork (fork (fork
    (finish (stop 161 169 true 81 1448741656319258255163423))
    (finish (stop 87 93 false 80 0)))
    (finish (stop 87 92 false 80 0))) (fork
    (finish (stop 168 174 true 83 5095370690866338659827775)) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 97 112 false 80 0))
    (finish (stop 166 186 true 81 1724693336747585671520383)))
    (finish (stop 96 110 false 80 0)))
    (finish (stop 95 109 false 80 0)))
    (finish (stop 94 103 false 80 0)))
    (finish (stop 93 102 false 80 0)))
    (finish (stop 92 100 false 80 0)))
    (finish (stop 164 173 true 80 1208925819614629174706175)))))))))).

Theorem result : confirms 862346668373792835760191 0 data=true.
Proof. vm_compute;reflexivity. Qed.
