(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 155 155 148 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 266 263 true 140 1062292100417467426783857486826491361624128))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 267 263 true 140 1097289469903611756295168981746303237095456))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 267 263 true 140 888286402556199965884181756369745389551712))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 266 263 true 139 609812441769636214687506981011968506200080))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 266 263 true 139 645943347830261645748990073471357731995728))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 266 263 true 139 597004244465761936518879719577700723064880))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 266 263 true 139 616612916508673054449601249579328484671600))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 272 true 141 1482463467310206815531873500229785200705544))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 267 266 true 139 635432271466613959240815364864177239752776))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 275 272 true 143 5834454975980871327325843407180213371535400))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 267 265 true 139 459546434998492938030006074548068185800808))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 271 267 true 141 1828263454057027291746423946256994921349144))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 271 267 true 141 1548347874515085572466046329127025363648600))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 142 3198715539485000535122065567814131396902968))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 277 273 true 144 11460710117897207449446456778301953361838200))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 275 276 true 143 5605635407102710135527791311961152798866436))
    (finish (stop 137 139 false 139 0)))
    (finish (stop 268 270 true 139 132))) (fork
    (finish (stop 274 273 true 142 3208919709635750199535751634341368407523396))
    (finish (stop 137 137 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 140 983818834681696062017611003011114425384996))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 268 268 true 139 508808782404481373546382326502739171868772))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 268 267 true 139 633506426154299093749873966918627533783060))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 270 268 true 140 1090960602956610364038120970042062380466260))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 141 1443057734557743307783699114004080138125364))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 575417482463306941716566461167120045572212))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 267 264 true 139 537070464452911878100578029533510949928972))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 269 true 139 594180259038674877560295518674356424147020))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 573773087979545928304785928825680632479788))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 269 true 140 765118255881751210518033285775029421736044))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 276 274 true 143 5618660484104609224863103711217203980271644))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 483800505181676327198254772327200497598556))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 282 278 true 146 44830802672662551944157335076983491560210492))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 609786001522321726526367296517728634929276))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 133 131 false 139 0))
    (finish (stop 265 262 true 139 130))) (fork
    (finish (stop 266 265 true 139 571526512218701750598195305103627604983874))
    (finish (stop 135 133 false 139 0)))) (fork (fork
    (finish (stop 275 273 true 143 5611611046053204694775734105850441868771362))
    (finish (stop 136 134 false 139 0))) (fork
    (finish (stop 267 265 true 139 495016091916223937878804088267802954170466))
    (finish (stop 136 134 false 139 0))))) (fork (fork (fork
    (finish (stop 268 266 true 139 590054455778913492230847756250621776232466))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 266 true 139 681727618981340321814902184409265910841426))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 917023297041998665376270948840191727501362))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 274 274 true 142 2902161969229021361609289722220728647942258))
    (finish (stop 137 134 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 276 true 139 603958077203864888121349000094636716044298))
    (finish (stop 140 145 false 139 0)))
    (finish (stop 271 274 true 139 138))) (fork
    (finish (stop 273 274 true 140 938878766424353948491968669413959052296266))
    (finish (stop 140 143 false 139 0)))) (fork (fork
    (finish (stop 274 277 true 140 879281007355017441570671906226245608669226))
    (finish (stop 141 143 false 139 0))) (fork
    (finish (stop 275 278 true 140 739345755617837164496576428603823565570154)) (fork (fork (fork (fork (fork
    (finish (stop 147 155 false 139 0))
    (finish (stop 280 292 true 142 3050800133864501963716194280357035541237994)))
    (finish (stop 146 154 false 139 0)))
    (finish (stop 145 150 false 139 0)))
    (finish (stop 144 149 false 139 0)))
    (finish (stop 143 147 false 139 0)))))) (fork (fork (fork
    (finish (stop 270 270 true 139 609044421174225240274160905320691794968602))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 270 true 139 479124159128671618698857887587577098141786))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 270 270 true 139 590498197828137170920325243616550954467386))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 271 true 140 1129737458177515698698403696673470462034042))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 270 274 true 140 944455511789745543236442475725857129490438))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 269 true 139 134))) (fork
    (finish (stop 271 271 true 140 748570547393041113369336112608402925944902))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 275 273 true 142 3160299977791987892673375148186895822880806))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 478180186503622629985342322639630220918886))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 273 270 true 141 1688966325884968500889802076844100797071382))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 891896677582539478295936815345810467192918))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 141 1811597068546344344845885245909700702109750))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 939859897435632036085840665726543800041590))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork
    (finish (stop 269 265 true 139 653093802293565737653707887179666363514894))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 281 279 true 145 22508797228655685460486274755459090829279310))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 139 479093895320273323767594729248287031820334))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 271 true 141 1711543210388564946100145854572297843638382))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 269 265 true 139 691359339827246441766066630704791986110494))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 641338154064380585181624538267636641824862))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 1078493854022934882492818486000025033769022))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 522673715590561479879743397015195972796542))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 132 129 false 139 0))
    (finish (stop 264 260 true 139 129))) (fork
    (finish (stop 271 267 true 142 2988999819267703262272356905698222351056961))
    (finish (stop 134 131 false 139 0)))) (fork (fork
    (finish (stop 266 263 true 139 500691536110052269201724703070572813221921))
    (finish (stop 135 132 false 139 0))) (fork
    (finish (stop 266 263 true 139 543443386881864295108115016017703035994209))
    (finish (stop 135 132 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 140 1102367859078452852638745172872967003045905))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 273 273 true 142 2793291983228718679492062109653632731316305))
    (finish (stop 136 132 false 139 0)))) (fork (fork
    (finish (stop 267 264 true 139 551927294047125463414075177839334499811377))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 267 264 true 139 650130729650385493100743648411357653500017))
    (finish (stop 136 132 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 272 true 140 707650750725612911597928488582594606940169))
    (finish (stop 137 140 false 139 0)))
    (finish (stop 268 268 true 139 137))) (fork
    (finish (stop 278 276 true 144 11437864445805921519883976281637934780645449))
    (finish (stop 137 138 false 139 0)))) (fork (fork
    (finish (stop 272 269 true 141 1573208233684532890905090211946423853776937))
    (finish (stop 137 137 false 139 0))) (fork
    (finish (stop 268 266 true 139 476270449334459803313913549028750411169897))
    (finish (stop 137 137 false 139 0))))) (fork (fork (fork
    (finish (stop 274 271 true 142 2873819824059676341316779670105003372052505))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 267 true 140 919348505607351814415425382269936805609561))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 270 267 true 140 1128459864573105017077666221831515187183673))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 272 268 true 141 1551687593159479393392988209888863044239481))
    (finish (stop 137 136 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 270 273 true 140 1091680659579469972438162324623990372340741))
    (finish (stop 138 140 false 139 0)))
    (finish (stop 269 271 true 139 133))) (fork
    (finish (stop 273 273 true 141 1699578397983539635115975610472606461853765))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 269 269 true 139 647747606952251031392151254544172005195813))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 270 true 140 753672548801780802282322915295260823257189))
    (finish (stop 138 137 false 139 0))))) (fork (fork (fork
    (finish (stop 269 268 true 139 527561672515998972555687300377582204092437))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 268 true 139 505748411231839573225571109650126444953685))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 269 268 true 139 546436039373606932565602451289545925197877))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 271 true 141 1426803964499494977301929728961404110635125))
    (finish (stop 138 136 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 273 true 140 960932424139954475303320196256550016516109))
    (finish (stop 138 136 false 139 0)))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 270 true 139 468229467723663042235938340555306876010573))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 275 273 true 142 3041040804197131011346992511259010905669677))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 270 true 140 1103552995888548640918071601393007954231405))
    (finish (stop 138 135 false 139 0))))) (fork (fork (fork
    (finish (stop 273 271 true 141 1492161971172261946414751379096385492090909))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 273 271 true 141 1727680099246599502977771037093485843841117))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 275 272 true 142 2979879909428535237238096295396788339212349))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 269 true 140 784010573385842219819615095522793959194749))
    (finish (stop 138 135 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 134 132 false 139 0))
    (finish (stop 266 263 true 139 131))) (fork
    (finish (stop 285 282 true 148 178841011079799031557449541714251002526302275))
    (finish (stop 136 134 false 139 0)))) (fork (fork
    (finish (stop 274 270 true 142 2846283414477687840461459299055415374905379))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 270 267 true 140 697914945344835611932765276081486982807651))
    (finish (stop 137 135 false 139 0))))) (fork (fork (fork
    (finish (stop 273 270 true 141 1737925273701229825510672475364407904305171))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 267 true 139 575239269918827038540483120318108795928659))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 933260623456632778162918009953530138329139))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 267 true 139 601470351180691292825481079548614799261811))
    (finish (stop 138 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 277 280 true 143 5721988248822028852302275903320047381725195))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 139))) (fork
    (finish (stop 270 270 true 139 455084203832804380192167726824899720773707))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 139 477511747265612907659641248183068106162219))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 270 269 true 139 624395961807742419671663322356976239771755))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 139 490240266676348293688822302002407056343067))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 270 true 140 782784005423612029187709816003792245620827))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 274 271 true 141 1617838719318368856386249734207510159556667))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 278 275 true 143 5929079961230431787385839159891129316409467))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 142 146 false 139 0)) (fork (fork (fork (fork (fork (fork
    (finish (stop 286 301 true 145 22583860127808843943137245946031592657911943))
    (finish (stop 277 293 true 140 891093163984791061391943009127182008049799)))
    (finish (stop 148 162 false 139 0)))
    (finish (stop 147 160 false 139 0)))
    (finish (stop 146 156 false 139 0)))
    (finish (stop 145 154 false 139 0)))
    (finish (stop 144 151 false 139 0)))) (fork
    (finish (stop 276 279 true 140 808906015408437247963660028203253314355271))
    (finish (stop 143 148 false 139 0)))) (fork (fork
    (finish (stop 280 283 true 142 2862356450298165440390913190379502526529575))
    (finish (stop 143 147 false 139 0))) (fork
    (finish (stop 276 278 true 140 841312836155899918966224813137951671189607))
    (finish (stop 143 147 false 139 0))))) (fork (fork (fork (fork (fork
    (finish (stop 277 285 true 139 550100969782511451213081338599207760822295))
    (finish (stop 278 285 true 139 650675103425157814945306266423668838434327)))
    (finish (stop 147 154 false 139 0)))
    (finish (stop 146 150 false 139 0))) (fork
    (finish (stop 276 279 true 139 577012159249381927242007596570392391581783))
    (finish (stop 145 149 false 139 0)))) (fork (fork
    (finish (stop 279 284 true 141 1773115613249010208069623851486580110786615))
    (finish (stop 144 147 false 139 0))) (fork
    (finish (stop 275 278 true 139 690922078385032991408415679477240867848311))
    (finish (stop 144 147 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 273 280 true 139 479488355239071541359495429881799579828239))
    (finish (stop 143 150 false 139 0)))
    (finish (stop 274 278 true 139 143))) (fork
    (finish (stop 274 277 true 139 500130537898811723471141036983315022741583))
    (finish (stop 143 148 false 139 0)))) (fork (fork
    (finish (stop 274 276 true 139 505095264706044113925277945686128657956911))
    (finish (stop 143 147 false 139 0))) (fork
    (finish (stop 280 282 true 142 3086875977667779045399073801666113776386159))
    (finish (stop 143 147 false 139 0))))) (fork (fork (fork
    (finish (stop 277 279 true 140 863460231479124813127878297198202512736287))
    (finish (stop 144 147 false 139 0))) (fork
    (finish (stop 281 283 true 142 3039894584872535177207170470083022368538719))
    (finish (stop 144 147 false 139 0)))) (fork (fork
    (finish (stop 276 279 true 139 582792104242011548466315238703384582160447))
    (finish (stop 145 149 false 139 0))) (fork
    (finish (stop 277 281 true 139 543090657605817787687545873461102065483903)) (fork
    (finish (stop 147 153 false 139 0))
    (finish (stop 278 283 true 139 696898287454081973172991196020261297061887))))))))))).

Theorem result : confirms 445546581992395530695971504563591004024899 0 data=true.
Proof. vm_compute;reflexivity. Qed.
