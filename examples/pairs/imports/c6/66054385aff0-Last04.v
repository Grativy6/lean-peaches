(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 153 153 145 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 264 262 true 139 544299663987127378360761097860798780276800))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 267 263 true 140 860988529577023594359860953785525505884192))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 269 265 true 141 1834335619583772088420009620240131994681440))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 275 276 true 144 11270573007596042205007218987639401138356240))
    (finish (stop 135 132 false 139 0)))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 274 273 true 143 5772108296287445366040791479361170168610896))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 266 263 true 139 639375739034712959000083320911447415849008))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 266 263 true 139 447487263236983498444812454457498562199664))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 278 279 true 145 22316274982469786758810930136160412310876168))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 267 266 true 139 605933863856242530193313437287683742236744))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 267 265 true 139 447824240677057652720258076716010982866984))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 271 268 true 141 1446577913240977766195525502863884903514216))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 271 267 true 141 1514500716524207349309665852090112112853016))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 267 264 true 139 564177699660258950245544501654782761500760))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 142 3086881232978447813295849631510157435338808))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 275 271 true 143 5820189603815731479077559285512963488743544))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 136 139 false 139 0)) (fork (fork
    (finish (stop 139 142 false 139 0))
    (finish (stop 272 279 true 141 1734643831062494232254548368100120174019844)))
    (finish (stop 138 141 false 139 0))))
    (finish (stop 268 270 true 139 132))) (fork
    (finish (stop 270 270 true 140 990997682286877694265799636333508507467844))
    (finish (stop 137 137 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 516753717956837866373642972500797689954340))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 268 268 true 139 595285296249324108590323902249616397041764))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 141 1536783030654352714023028931640100095262740))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 446865322103291122515518771497683562528852))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 276 276 true 143 5795818971538606588620845904715507031867444))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 270 268 true 140 768697866874399988963763238188364389679220))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 271 273 true 141 1642845070013562948482490648149674354475020))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 272 true 141 1602929747586745576079687015205645309706316))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 513956189157763744307815007239551756271660))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 268 true 139 509194346792305594241594115568658068537452))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 268 267 true 139 599496415149549416436838832864632634343452))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 962049277596505751876938347310601566421084))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 141 1481364804735432411891647686363293373431868))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 270 true 141 1829358004566965179579101889553185904787580))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 133 131 false 139 0))
    (finish (stop 265 262 true 139 130))) (fork
    (finish (stop 266 265 true 139 515057796796902564824039279009965203783746))
    (finish (stop 135 133 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 140 1063464687317456095876523185969678671413282))
    (finish (stop 136 134 false 139 0))) (fork
    (finish (stop 275 273 true 143 5740771972928765714160929986841708154847330))
    (finish (stop 136 134 false 139 0))))) (fork (fork (fork
    (finish (stop 268 266 true 139 680853526600629978728595220040725776302098))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 266 true 139 629586130594817730164426155126310943326290))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 266 true 139 461681620016657841971909746067782059950130))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 269 true 141 1779767166500221538192806655748246809346162))
    (finish (stop 137 134 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 272 277 true 140 1123825149680796018742763356037684967967754))
    (finish (stop 140 145 false 139 0)))
    (finish (stop 271 274 true 139 138))) (fork
    (finish (stop 271 273 true 139 590998919290870362920274343282898355880010))
    (finish (stop 140 143 false 139 0)))) (fork (fork (fork
    (finish (stop 273 277 true 139 522539492088565160774570857029592040865834))
    (finish (stop 274 280 true 139 583045915142397732974376856300723668048682)))
    (finish (stop 142 146 false 139 0))) (fork
    (finish (stop 280 281 true 143 5946051801299308090725042580696357052350570))
    (finish (stop 141 143 false 139 0))))) (fork (fork (fork
    (finish (stop 270 270 true 139 486249363210709114740406195553287144472602))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 276 275 true 142 2880107730954435104882632383447617614381146))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 140 1090587703744441550296827196809786572144698))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 270 true 139 607063742586954218818660299658274489237626))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 268 271 true 139 495604730204934344711716771450045209718278))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 269 true 139 134))) (fork
    (finish (stop 275 274 true 142 3095184730334142860429882577491261713809478))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1399287590071708876756551258343403761434662))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 463008359986694595340121568996853215658086))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 1116329357031089284612901350443485826646038))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 266 true 139 454475688926418539494783434657867805753430))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 139 483771459929248597484760459671403308777526))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 266 true 139 634966896674471172822657017467679482577014))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 272 275 true 141 1476358325386901220198912758385426516803598))
    (finish (stop 138 137 false 139 0)))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 271 true 140 985742359062069790322462565653150108221518))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 1058572614485719688158780433241971357646894))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 271 true 141 1510564602039883558575026678961439883919470))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 269 265 true 139 530988356015892912211993997835602231296030))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 607737744480673413363632960989197655605342))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 279 276 true 144 11170777182851091235241274600255593740501054))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 270 true 141 1568021146771684439639230191045587918389374))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 132 129 false 139 0))
    (finish (stop 264 260 true 139 129))) (fork
    (finish (stop 267 264 true 140 852103485926112502974090357957750381609025))
    (finish (stop 134 131 false 139 0)))) (fork (fork
    (finish (stop 268 264 true 140 1103250083091458131494885884837512349745185))
    (finish (stop 135 132 false 139 0))) (fork
    (finish (stop 270 266 true 141 1617505201521568945223437337187222365929569))
    (finish (stop 135 132 false 139 0))))) (fork (fork (fork
    (finish (stop 271 267 true 141 1791251770665458584051703304357551092531217))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 269 266 true 140 699914969246227202373144414420836961747025))
    (finish (stop 136 132 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 140 924653535414893512909857913725758006624305))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 273 272 true 142 3062174435361609534389450016137276528001137))
    (finish (stop 136 132 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 267 270 true 139 626174403636194519599923899137270265016329))
    (finish (stop 137 140 false 139 0)))
    (finish (stop 268 268 true 139 137))) (fork
    (finish (stop 268 267 true 139 693872747079163934787887572350789660704841))
    (finish (stop 137 138 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 915382415478600107664011140896929699856425))
    (finish (stop 137 137 false 139 0))) (fork
    (finish (stop 268 266 true 139 653011104409689103379394655945029209555049))
    (finish (stop 137 137 false 139 0))))) (fork (fork (fork
    (finish (stop 270 267 true 140 1054872193713776063268795842454087180222489))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 268 265 true 139 601519968061488591410833196235628086296665))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 268 265 true 139 633129143579115986732147934868004600283193))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 267 true 140 876567377188337481881652988744234912710777))
    (finish (stop 137 136 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 137 140 false 139 0)) (fork
    (finish (stop 139 142 false 139 0))
    (finish (stop 271 276 true 140 857222286889663971921998962740809709524741))))
    (finish (stop 269 271 true 139 133))) (fork
    (finish (stop 271 271 true 140 997418163502813163630494625708218827931717))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 269 269 true 139 529919084939663651276105084277043633324069))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 279 278 true 144 11291420155689503773455070042756409351733349))
    (finish (stop 138 137 false 139 0))))) (fork (fork (fork
    (finish (stop 275 272 true 142 2967465426052200184455545057740562211274773))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 770140651491194856706666402245048971296853))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 1095974837382702668232249969563916042240053))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 983075758034591220945689240870378362896501))
    (finish (stop 138 136 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 268 265 true 139 632180220063515551365276751702639377448973))
    (finish (stop 138 136 false 139 0)))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 270 true 139 523194676190208288781107867652713407840333))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 273 272 true 141 1821177687686660861100355701377616096264237))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 279 277 true 144 11268773250682854005917797524266887376011373))
    (finish (stop 138 135 false 139 0))))) (fork (fork (fork
    (finish (stop 269 268 true 139 574440110584149404162882025263827842498589))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 268 true 139 478014620474002480470037341177255051657309))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1479898065206310207996526577379361167507517))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 269 true 140 958235145249362713112862894527859283460221))
    (finish (stop 138 135 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 134 132 false 139 0))
    (finish (stop 266 263 true 139 131))) (fork
    (finish (stop 267 266 true 139 542478597897516711742917974797580540837955))
    (finish (stop 136 134 false 139 0)))) (fork (fork
    (finish (stop 268 266 true 139 627834726293653343180973354407054031192099))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 270 267 true 140 1041365678257114150376847425200560973807715))
    (finish (stop 137 135 false 139 0))))) (fork (fork (fork
    (finish (stop 269 267 true 139 637590062147413911761082840853997876674579))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 279 279 true 144 11285955885494558852092212385453276036857939))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 141 1434006022989068429817703531989433277481011))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 273 270 true 141 1395556472774583174961707032588333770342515))
    (finish (stop 138 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 273 true 139 531265669065874854278553281012049605406731))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 139))) (fork
    (finish (stop 274 273 true 141 1830250561411442974669889007087619718250571))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 139 530776055805008671827429626796088867422251))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 276 275 true 142 2854594569248048742549832822835286623912043))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 139 625307141360852291819982748901049603457051))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 512254448069378871807569195420597794898011))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 938878220553978650715944291907540795523131))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 278 275 true 143 5602408888986330862460999536756631833411707))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 140 143 false 139 0))
    (finish (stop 272 275 true 139 135))) (fork
    (finish (stop 279 283 true 142 2807728464491146702915820464568455699365959))
    (finish (stop 142 144 false 139 0)))) (fork (fork
    (finish (stop 277 280 true 140 898488556322550440713724470673293587775527))
    (finish (stop 144 148 false 139 0))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 278 293 true 140 1004019109874129107537458781171481483149415))
    (finish (stop 279 297 true 140 891093163984791061391943009127182008049767)))
    (finish (stop 150 163 false 139 0)))
    (finish (stop 149 161 false 139 0)))
    (finish (stop 148 158 false 139 0)))
    (finish (stop 147 156 false 139 0)))
    (finish (stop 146 152 false 139 0)))
    (finish (stop 145 150 false 139 0))))) (fork (fork (fork (fork (fork
    (finish (stop 281 294 true 141 1467731056301608553854277495365100363710487))
    (finish (stop 278 285 true 139 569172174039657353891184365352353029119511)))
    (finish (stop 147 154 false 139 0)))
    (finish (stop 146 150 false 139 0))) (fork
    (finish (stop 276 279 true 139 544811872308600140418711908924119591157847))
    (finish (stop 145 149 false 139 0)))) (fork (fork
    (finish (stop 277 279 true 140 982275138086674892740214518085744026714167))
    (finish (stop 144 147 false 139 0))) (fork
    (finish (stop 279 284 true 141 1598497686259040990773168679323695658827895))
    (finish (stop 144 147 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 281 287 true 143 5634924499433530404125011136726316472410127))
    (finish (stop 143 150 false 139 0)))
    (finish (stop 274 278 true 139 143))) (fork
    (finish (stop 274 277 true 139 570710095058487888137498817223372899876943))
    (finish (stop 143 148 false 139 0)))) (fork (fork
    (finish (stop 276 278 true 140 769436233436720946974186936111464951316527))
    (finish (stop 143 147 false 139 0))) (fork
    (finish (stop 280 282 true 142 3063213933192688206880681821502386391220335))
    (finish (stop 143 147 false 139 0))))) (fork (fork (fork
    (finish (stop 279 282 true 141 1594278358197442935545337413887730674303007))
    (finish (stop 144 147 false 139 0))) (fork
    (finish (stop 281 283 true 142 3167883481114278761862259759095852757418079))
    (finish (stop 144 147 false 139 0)))) (fork (fork
    (finish (stop 278 280 true 140 1114696596117029896324102909713434581925951))
    (finish (stop 145 149 false 139 0))) (fork
    (finish (stop 281 285 true 141 1471380954566137916015631802534965746335871)) (fork
    (finish (stop 147 153 false 139 0))
    (finish (stop 278 283 true 139 696898287454081973172991196020261297061887))))))))))).

Theorem result : confirms 445546581992395530695971504563591004024883 0 data=true.
Proof. vm_compute;reflexivity. Qed.
