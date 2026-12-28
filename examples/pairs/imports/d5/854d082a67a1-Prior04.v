(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 94 94 86 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 151 146 true 82 3097872412762487260184640))) (fork
    (finish (stop 152 149 true 82 3051285226421237265203232))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 148 149 true 80 936917150283386087014416))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 149 146 true 80 1205995043610322668617776))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 155 155 true 83 4846552811234136058146824))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 150 148 true 80 72))) (fork
    (finish (stop 154 152 true 82 2549762196287075232251944))
    (finish (stop 77 75 false 80 0)))) (fork (fork
    (finish (stop 150 146 true 80 1048540073948614083215384))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 150 146 true 80 1076404410189099755896888))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 150 152 true 80 1094454211215169990706436))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 150 true 80 906694364710971881029700))) (fork
    (finish (stop 153 151 true 81 1226515658598643570573348))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 158 159 true 84 10486275176524724666630164))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 153 151 true 81 1702431563818580809089076))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 81 1535128369712943538307084))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 151 148 true 80 1019895672601278668603436))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 155 150 true 82 2872851747245483895029788))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 155 150 true 82 2602023932061174512746556))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 75 73 false 80 0))
    (finish (stop 151 148 true 81 1284483683340543498125378))) (fork
    (finish (stop 152 149 true 81 1215327736994988686311458))
    (finish (stop 77 74 false 80 0)))) (fork (fork (fork
    (finish (stop 156 157 true 83 4997955124251359792070674))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 151 149 true 80 925554931043641625411634))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 155 true 80 1113161887449146753223690))
    (finish (stop 81 83 false 80 0)))
    (finish (stop 154 157 true 80 74))) (fork (fork (fork
    (finish (stop 163 168 true 84 9948992806264456202944554))
    (finish (stop 160 165 true 82 3268488722613542148430634)))
    (finish (stop 83 87 false 80 0)))
    (finish (stop 82 85 false 80 0)))) (fork (fork (fork
    (finish (stop 154 158 true 81 1485853215785265630543898))
    (finish (stop 80 80 false 80 0)))
    (finish (stop 80 79 false 80 0))) (fork
    (finish (stop 155 155 true 81 1472345324987201571782714))
    (finish (stop 80 79 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 159 160 true 84 10008652730310673859292678))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 156 155 true 82 3022314549036572936765510))) (fork
    (finish (stop 152 151 true 80 1178812283678014193008678))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 155 156 true 82 2638287027914508548964374))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 153 true 81 1476588076124154768654390))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 157 156 true 83 4924496494024268982386702))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 158 157 true 83 5540766702214557439361070))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 152 149 true 80 920283297760504409227294))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 149 true 80 935028563608189752311870))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 74 71 false 80 0))
    (finish (stop 160 154 true 86 39365647001201362501369921))) (fork
    (finish (stop 151 147 true 81 1736106590215569812750369))
    (finish (stop 76 72 false 80 0)))) (fork (fork (fork
    (finish (stop 157 157 true 84 10465614888805162185392145))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 156 152 true 83 5652613723372243413631025))
    (finish (stop 77 74 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 154 155 true 82 3119786201882913526640649))
    (finish (stop 78 78 false 80 0)))
    (finish (stop 151 149 true 80 73))) (fork
    (finish (stop 151 148 true 80 980543573346350023049257))
    (finish (stop 78 76 false 80 0)))) (fork (fork (fork
    (finish (stop 152 148 true 81 1718687600435754289856537))
    (finish (stop 78 76 false 80 0)))
    (finish (stop 78 75 false 80 0))) (fork
    (finish (stop 155 153 true 82 3011394076544936882208825))
    (finish (stop 78 75 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 151 153 true 80 1130747525914379677210373))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 160 158 true 84 9973638011820690691326021))) (fork
    (finish (stop 154 152 true 81 1874910844343477340209189))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 153 155 true 81 1638569694885502313824277))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 152 true 81 1641372840934602193240117))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 151 152 true 80 1029120511840581027168269))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 150 true 80 77))) (fork
    (finish (stop 154 151 true 81 1777703398584136274804781))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 157 159 true 83 5251712947699665132847133))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 151 true 82 2611468665026913803173949))
    (finish (stop 79 77 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 76 74 false 80 0))
    (finish (stop 158 154 true 84 10351427330450262308421699))) (fork
    (finish (stop 153 150 true 81 1225838635097929728131107))
    (finish (stop 78 75 false 80 0)))) (fork (fork (fork
    (finish (stop 153 154 true 81 1617963192849456339877907))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 150 true 80 884604158999123697074227))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 80 1184806016785666218242059))
    (finish (stop 80 81 false 80 0)))
    (finish (stop 153 152 true 80 75))) (fork
    (finish (stop 153 151 true 80 1023695908887716020879403))
    (finish (stop 80 79 false 80 0)))) (fork (fork (fork
    (finish (stop 156 158 true 82 2486198671310876689039387))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 157 156 true 82 3184941044790396343812155))
    (finish (stop 80 78 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 82 84 false 80 0))
    (finish (stop 160 162 true 82 3248988140214315907022919))) (fork
    (finish (stop 164 166 true 83 5019553242811508207910951)) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 92 102 false 80 0))
    (finish (stop 161 178 true 81 1724693336747585671520359)))
    (finish (stop 91 101 false 80 0)))
    (finish (stop 90 98 false 80 0)))
    (finish (stop 89 97 false 80 0)))
    (finish (stop 88 95 false 80 0)))
    (finish (stop 87 94 false 80 0)))
    (finish (stop 86 89 false 80 0))))) (fork (fork (fork (fork (fork
    (finish (stop 161 173 true 81 1891547522715193054461975))
    (finish (stop 164 175 true 82 2747485736693629062700567)))
    (finish (stop 88 98 false 80 0)))
    (finish (stop 87 96 false 80 0)))
    (finish (stop 86 88 false 80 0))) (fork
    (finish (stop 162 164 true 82 3048851343308108733612087))
    (finish (stop 85 87 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 158 161 true 81 1211822238502631494721551))
    (finish (stop 84 88 false 80 0)))
    (finish (stop 157 159 true 80 79))) (fork
    (finish (stop 159 162 true 81 1608659234904791217864751))
    (finish (stop 84 86 false 80 0)))) (fork (fork
    (finish (stop 158 158 true 80 956511144076264429584415))
    (finish (stop 85 87 false 80 0))) (fork
    (finish (stop 171 174 true 86 38687249541146620031139903)) (fork
    (finish (stop 87 92 false 80 0))
    (finish (stop 160 166 true 80 1208925819614629174706175)))))))))).

Theorem result : confirms 862346668373792835760179 0 data=true.
Proof. vm_compute;reflexivity. Qed.
