(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 97 97 91 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 147 143 true 80 881901940675906243657792))) (fork
    (finish (stop 154 150 true 83 5299198195162271843352608))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 154 154 true 83 5098158513013038859157520))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 155 151 true 83 5121317450536294138511408))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 149 149 true 80 1172580799660759388956680))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 152 152 true 81 1246704751477586336415816))) (fork
    (finish (stop 152 151 true 81 1926443490549811820625960))
    (finish (stop 77 75 false 80 0)))) (fork (fork
    (finish (stop 150 146 true 80 1115990733791347255279640))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 152 151 true 81 1716719720025173463662648))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 77 78 false 80 0)) (fork (fork
    (finish (stop 80 83 false 80 0))
    (finish (stop 155 159 true 82 2600028442800021699614340)))
    (finish (stop 79 80 false 80 0))))
    (finish (stop 155 153 true 82 2717721910891480820482116))) (fork
    (finish (stop 153 151 true 81 1869075866077353302032420))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 150 152 true 80 1146902480874635859591188))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 149 true 80 1181274222305732594761780))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 150 151 true 80 1181124902838554259423244))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 155 151 true 82 2898708512158232285806636))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 153 149 true 81 1800221784305005118881820))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 153 149 true 81 1848732691067171262955580))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 75 73 false 80 0))
    (finish (stop 151 148 true 81 1722483174626703091695682))) (fork
    (finish (stop 150 148 true 80 1115184935244380355166242))
    (finish (stop 77 74 false 80 0)))) (fork (fork (fork
    (finish (stop 150 152 true 80 1203224228125180928458770))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 149 true 80 939084190180625705074738))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 158 true 81 1447385199101460508390410))
    (finish (stop 80 82 false 80 0)))
    (finish (stop 157 157 true 82 3116761878693965841039434))) (fork
    (finish (stop 159 158 true 83 5080422156145358624784426))
    (finish (stop 80 80 false 80 0)))) (fork (fork (fork
    (finish (stop 153 152 true 80 1146121378880133999362074))
    (finish (stop 81 81 false 80 0)))
    (finish (stop 81 80 false 80 0))) (fork (fork (fork
    (finish (stop 157 162 true 81 1366323852373857549680698))
    (finish (stop 160 165 true 82 2679375512187016328887098)))
    (finish (stop 83 86 false 80 0)))
    (finish (stop 82 84 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 153 154 true 81 1211368803364259159490822))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 156 155 true 82 2498131869438042318045254))) (fork
    (finish (stop 158 157 true 83 4919666027071719251902502))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 81 1478695835760706644344854))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 151 true 80 1134846145372808904966198))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 155 155 true 82 2674701443474737698045966))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 154 152 true 81 1313173564151432115912750))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 157 153 true 83 5606301199404280798248990))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 149 true 80 972364773613377884782654))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 75 73 false 80 0))
    (finish (stop 155 152 true 83 4980916047806758289145921))) (fork (fork
    (finish (stop 161 163 true 86 39275050706079874415591457))
    (finish (stop 77 76 false 80 0)))
    (finish (stop 77 75 false 80 0)))) (fork (fork (fork
    (finish (stop 152 152 true 81 2067361506143111511801873))
    (finish (stop 78 76 false 80 0)))
    (finish (stop 78 75 false 80 0))) (fork
    (finish (stop 157 155 true 83 5361805743499003557838897))
    (finish (stop 78 75 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 155 157 true 82 2545674316869169097455625))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 154 154 true 81 1624494070107157953511497))) (fork
    (finish (stop 156 154 true 82 2977034325915183209250857))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 152 148 true 80 1034157253417652908458009))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 153 true 81 1653260614568603392409657))
    (finish (stop 79 77 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 80 81 false 80 0))
    (finish (stop 154 155 true 80 945653888194646454042693))) (fork (fork
    (finish (stop 158 162 true 81 1649286742126832033726501)) (fork
    (finish (stop 85 92 false 80 0))
    (finish (stop 179 186 true 91 1238316403087645702900667813))))
    (finish (stop 83 85 false 80 0)))) (fork (fork (fork
    (finish (stop 155 160 true 80 1167336109396507726184469))
    (finish (stop 83 85 false 80 0)))
    (finish (stop 83 84 false 80 0))) (fork (fork
    (finish (stop 161 166 true 82 3083182663821722537426997))
    (finish (stop 160 164 true 81 1724693336747585671520437)))
    (finish (stop 84 85 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 156 true 80 1204116498579639868817421))
    (finish (stop 81 84 false 80 0)))
    (finish (stop 156 155 true 81 1813388729421943762059341))) (fork
    (finish (stop 162 161 true 84 10422002954513683989921837))
    (finish (stop 81 82 false 80 0)))) (fork (fork
    (finish (stop 156 153 true 81 1472404560613807935717405))
    (finish (stop 81 81 false 80 0))) (fork
    (finish (stop 160 159 true 83 5164018429482399298486333))
    (finish (stop 81 81 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 79 80 false 80 0)) (fork (fork (fork
    (finish (stop 153 159 true 80 910974009336072497004611))
    (finish (stop 160 165 true 83 5072725643937341145517635)))
    (finish (stop 82 85 false 80 0)))
    (finish (stop 81 83 false 80 0)))) (fork
    (finish (stop 155 155 true 81 1723892315813563986870307))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 164 166 true 86 39490853673521034930683923))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 157 156 true 82 3056605929376891405336627))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 80 998183782216836555898891))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 157 157 true 82 3022314549036572936765515))) (fork
    (finish (stop 155 155 true 81 1860605559756730702757931))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 154 151 true 81 1870145200630858763993115))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 155 true 81 1575019902501468936077371))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 160 161 true 84 9834416984687919391077383))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 153 true 80 1076699558094279108722759))) (fork
    (finish (stop 155 154 true 81 1983814301293717936406567))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 152 154 true 80 1034386509117926888439831))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 154 true 81 1902717664059634569183287))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 154 true 81 1411110875337153512472591))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 79))) (fork
    (finish (stop 153 151 true 80 1192096295649110231351343))
    (finish (stop 80 79 false 80 0)))) (fork (fork
    (finish (stop 153 150 true 80 1192716296846781622255647))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 153 150 true 80 1158750675734139194310719))
    (finish (stop 80 78 false 80 0))))))))).

Theorem result : confirms 862346668373792835760218 0 data=true.
Proof. vm_compute;reflexivity. Qed.
