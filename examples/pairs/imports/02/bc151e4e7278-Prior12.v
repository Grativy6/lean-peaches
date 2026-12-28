(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 96 96 86 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 149 145 true 81 1284483683340543498125376))) (fork
    (finish (stop 148 145 true 80 1022374339472268132876320))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 154 154 true 83 5132640669799511193813008))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 149 146 true 80 1005637038897618311184432))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 149 149 true 80 898270322944918717909000))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 150 148 true 80 72))) (fork
    (finish (stop 154 152 true 82 2809443599135935712722984))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 82 2613605574226910445043736))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 158 155 true 84 10278316542617876017709112))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 77 78 false 80 0)) (fork (fork
    (finish (stop 80 83 false 80 0))
    (finish (stop 153 158 true 81 1462767263357641495622276)))
    (finish (stop 79 80 false 80 0))))
    (finish (stop 155 153 true 82 3173430276488401583603780))) (fork
    (finish (stop 155 152 true 82 3055567777076873130934308))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 152 154 true 81 1511049979603438540947476))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 157 155 true 83 5069563065403271165247540))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 150 151 true 80 961887352242038233301004))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 151 148 true 80 1054810888184280777752620))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 158 159 true 84 10126620244746773209284636))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 155 150 true 82 3027036915519442581979196))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 75 73 false 80 0))
    (finish (stop 151 148 true 81 1888946593147858085478466))) (fork
    (finish (stop 152 149 true 81 1909646176378443293261858))
    (finish (stop 77 74 false 80 0)))) (fork (fork (fork
    (finish (stop 154 156 true 82 3170110396652803576561682))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 153 150 true 81 1858340116569449312550962))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 82 88 false 80 0)) (fork (fork (fork (fork
    (finish (stop 89 98 false 80 0))
    (finish (stop 162 178 true 82 3142079630711396616861834)))
    (finish (stop 88 97 false 80 0)))
    (finish (stop 160 171 true 81 1401565000723807024087690)))
    (finish (stop 85 91 false 80 0))))
    (finish (stop 157 159 true 81 1511157274518286468382794))) (fork
    (finish (stop 156 157 true 81 1747415104285883599159338))
    (finish (stop 81 81 false 80 0)))) (fork (fork (fork
    (finish (stop 156 159 true 82 2998357147387601769988122))
    (finish (stop 80 80 false 80 0)))
    (finish (stop 80 79 false 80 0))) (fork
    (finish (stop 155 155 true 81 2028758213477392749428794))
    (finish (stop 80 79 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 151 153 true 80 966435981311354380307206))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 156 155 true 82 2720083094132915643088966))) (fork
    (finish (stop 152 151 true 80 1198605559698103086350374))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 151 153 true 80 864043494571586262925334))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 153 true 81 1820112783809593007407158))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 151 152 true 80 901475556990718619025422))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 152 150 true 80 1121338987088046192590894))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 152 149 true 80 1193336285955546004062238))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 151 true 81 1671717734935854405648446))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 74 71 false 80 0))
    (finish (stop 150 146 true 81 1284483683340543498125377))) (fork
    (finish (stop 153 150 true 82 3252032270819175918731297))
    (finish (stop 76 72 false 80 0)))) (fork (fork (fork
    (finish (stop 155 155 true 83 4839300232471328301514769))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 152 148 true 81 1257079094960409307775025))
    (finish (stop 77 74 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 156 156 true 83 5253709721062746312255497))
    (finish (stop 78 78 false 80 0)))
    (finish (stop 151 149 true 80 73))) (fork
    (finish (stop 155 153 true 82 3184324438695927842078761))
    (finish (stop 78 76 false 80 0)))) (fork (fork (fork
    (finish (stop 152 148 true 81 1804291642603716307058713))
    (finish (stop 78 76 false 80 0)))
    (finish (stop 78 75 false 80 0))) (fork
    (finish (stop 151 147 true 80 1056099733110716270379065))
    (finish (stop 78 75 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 78 79 false 80 0)) (fork
    (finish (stop 80 81 false 80 0))
    (finish (stop 156 158 true 82 3043596336900466649232261))))
    (finish (stop 154 153 true 81 1662273001970115115221061))) (fork
    (finish (stop 154 152 true 81 1905052382001762997895205))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 155 true 81 1670676542410240955514901))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 153 true 82 2997419046613236043481141))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 154 true 81 1649244556867391905136653))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 150 true 80 77))) (fork
    (finish (stop 158 156 true 83 4982574005506853253939245))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 159 160 true 84 10314344706985777873027101))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 150 true 81 1657550635487245470007357))
    (finish (stop 79 77 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 76 74 false 80 0))
    (finish (stop 152 149 true 81 1284483683340543498125379))) (fork
    (finish (stop 151 149 true 80 1045402874443579191722019))
    (finish (stop 78 75 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 81 1633890070130588159836179))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 151 true 81 1477588447198583694819379))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 154 true 81 2012270730790677603485707))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 75))) (fork
    (finish (stop 159 158 true 83 5619047862438155356471339))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 153 150 true 80 1198570277889375115149339))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 157 156 true 82 3244683707776866243838011))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 81 83 false 80 0))
    (finish (stop 161 162 true 83 4911261142184431022243911))) (fork
    (finish (stop 158 158 true 81 1542195905419704293916711))
    (finish (stop 83 85 false 80 0)))) (fork (fork (fork (fork
    (finish (stop 160 171 true 80 891701433614115042000919))
    (finish (stop 161 172 true 80 1036817920298406035389207)))
    (finish (stop 88 97 false 80 0)))
    (finish (stop 160 166 true 80 87))) (fork
    (finish (stop 160 165 true 80 1121156507986544581148727)) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 94 105 false 80 0))
    (finish (stop 163 182 true 81 1724693336747585671520375)))
    (finish (stop 93 104 false 80 0)))
    (finish (stop 92 102 false 80 0)))
    (finish (stop 91 101 false 80 0)))
    (finish (stop 90 98 false 80 0)))
    (finish (stop 89 97 false 80 0)))
    (finish (stop 88 95 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 158 161 true 81 1339684967787623529209871))
    (finish (stop 84 88 false 80 0)))
    (finish (stop 157 159 true 80 79))) (fork
    (finish (stop 159 162 true 81 1435040484418189795524655))
    (finish (stop 84 86 false 80 0)))) (fork (fork (fork
    (finish (stop 159 166 true 81 1993254996916245555576863))
    (finish (stop 85 88 false 80 0)))
    (finish (stop 85 87 false 80 0))) (fork
    (finish (stop 171 174 true 86 39537275508063156169605183)) (fork
    (finish (stop 87 92 false 80 0))
    (finish (stop 160 166 true 80 1208925819614629174706175)))))))))).

Theorem result : confirms 862346668373792835760187 0 data=true.
Proof. vm_compute;reflexivity. Qed.
