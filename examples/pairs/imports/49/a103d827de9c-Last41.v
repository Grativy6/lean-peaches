(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 150 150 146 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 266 263 true 140 1075235845216801389174243155469274470940736))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 265 262 true 139 542075626261902112036296696126839145365536))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 271 266 true 142 2838112856365652387923051265014211639509088))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 271 267 true 142 2987928177630283967356391650055667902840848))
    (finish (stop 135 132 false 139 0)))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 266 263 true 139 563972069090141293034394405380485042667600))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 266 263 true 139 449364439703383216692989952607845649219632))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 266 263 true 139 494717392383213129240830526923379765674096))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 266 269 true 139 558334343982041465030536976521270369830920))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 267 266 true 139 607022250197123129663639274234919268646984))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 142 3077945414368552311537599470907741270179880))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 271 268 true 141 1428952682323868727949789247196332604522600))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 271 267 true 141 1762281448588704417381889172007427931897880))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 267 264 true 139 502330914029238720356251069518682278330456))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 267 264 true 139 605116450047506011459505504836255920160824))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 269 266 true 140 877928506656021235735506487173961985556600))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 136 138 false 139 0)) (fork
    (finish (stop 268 272 true 139 132))
    (finish (stop 269 272 true 139 619542892490039003608114725444444247622532)))) (fork
    (finish (stop 268 269 true 139 550159134619548017074610977773681968676932))
    (finish (stop 137 137 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 141 1663294633662483545977676402019153987239972))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 272 271 true 141 1427934985649224828566062734252685054181476))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 268 267 true 139 678146338419705412106552702444943534194708))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 270 268 true 140 1071794656098881144228311128943937238073428))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 634087284977181375501484409936888993939508))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 466442054456876398792420743137096275853428))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 275 276 true 143 5909591138383356565261742977672535236083724))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 270 true 140 927055308559960577545413574514017038237772))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 141 1452500398300880430286527157933071824584748))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 269 true 140 838419198323308288787250178017719163551852))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 140 788779671758323015024508084711952006250524))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 455178753637689932008322477223104984645724))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 468052863536305623008877716269245178839100))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 609786001522321726526367296517728634929276))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 267 true 139 130))) (fork
    (finish (stop 270 270 true 140 712689060555844011412893294034265378390082))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 270 271 true 139 610737216419727386378402248236938085531682))
    (finish (stop 139 140 false 139 0))) (fork (fork (fork
    (finish (stop 273 277 true 140 895082530203694394016374075908358903169122))
    (finish (stop 272 277 true 139 662651421182765737718378341274941148465762)))
    (finish (stop 141 144 false 139 0)))
    (finish (stop 140 142 false 139 0))))) (fork (fork (fork
    (finish (stop 269 267 true 139 527845335381771887332794504597049639436306))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 273 270 true 141 1572769128083573924465251303683369384018002))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 139 647856308506933202413710782953436303327282))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 269 true 140 1081608770906135464772302650634839745626226))
    (finish (stop 138 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 274 true 140 913862337987182180631122826264081444880394))
    (finish (stop 138 142 false 139 0)))
    (finish (stop 269 270 true 139 138))) (fork
    (finish (stop 275 275 true 142 3114402352120198310865294409829276067037258))
    (finish (stop 138 140 false 139 0)))) (fork (fork
    (finish (stop 277 275 true 143 5583972225043020647301520510529321169846314))
    (finish (stop 138 139 false 139 0))) (fork
    (finish (stop 269 268 true 139 691675916812142511822836251056302358265962))
    (finish (stop 138 139 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 838134239657711973969019764484019771670554))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 273 270 true 141 1410846384550120776224761621991315466092634))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 139 648705699620152461095391708899573768388666))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 675120215971141911511335221144628131528826))
    (finish (stop 138 138 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 268 271 true 139 474801739809501797350840021268274672794118))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 269 true 139 134))) (fork
    (finish (stop 271 271 true 140 1041082374935329959078783197627290117734470))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 934654684954668074128834896063085477363750))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 270 true 140 774994030468168745341636432445687690428518))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 277 273 true 143 5867814543329883612240839381510441358327830))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 266 true 139 465994319521641966351675140811158720610390))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 873812366335324724202501393352557059899446))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 273 270 true 141 1728974706325288332857406380360814282408054))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 274 true 140 771949559186831740954116408173062160384014))
    (finish (stop 138 137 false 139 0)))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 279 278 true 144 11345573562453349490103739253426579067371598))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 723011635656479615878435589888001880096814))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 271 true 141 1654301335978083328949416307328385084817518))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 774187475515051288202679913619779275980830))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 450775012383676689718308848319552888504414))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 818188085218641120273905966477807357788222))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 277 273 true 143 5923635443359696771970425166172221025026174))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 267 true 139 129))) (fork
    (finish (stop 270 269 true 140 783550740875636822487248838001339442135105))
    (finish (stop 137 138 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 977055279220257751670010493247485781213217))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 270 true 140 888104264570847851933214349354260842414177))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 272 272 true 140 915660727236735574079066036166494146527249))
    (finish (stop 140 141 false 139 0)))
    (finish (stop 140 140 false 139 0))) (fork
    (finish (stop 271 271 true 139 589977491739502230399033280505822083809361))
    (finish (stop 140 140 false 139 0)))) (fork (fork
    (finish (stop 277 281 true 141 1443859764526527402391222183949523266568241)) (fork (fork (fork (fork (fork (fork
    (finish (stop 148 157 false 139 0))
    (finish (stop 276 291 true 140 891093163984791061391943009127182008049841)))
    (finish (stop 147 156 false 139 0)))
    (finish (stop 146 154 false 139 0)))
    (finish (stop 145 153 false 139 0)))
    (finish (stop 144 147 false 139 0)))
    (finish (stop 143 146 false 139 0)))) (fork
    (finish (stop 272 272 true 139 575967782853561896887948637290076108226673))
    (finish (stop 141 143 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 274 true 139 506693255492036214962922230312458351616009))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 272 true 139 137))) (fork
    (finish (stop 270 271 true 139 546745148926708793153919043408286101536841))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 270 270 true 139 585650072845992186618382527868323669999657))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 272 271 true 140 1031670256641744331328001014795696072556649))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 140 766191124509785357091770039128301865271321))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 269 true 139 484491790205931925019692228088671915475033))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 991997773461271482688693604653517156384825))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 269 true 139 490006608366151387387259434701746224496761))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 138 141 false 139 0)) (fork (fork (fork
    (finish (stop 142 148 false 139 0))
    (finish (stop 270 280 true 139 507738444708040388788794553970688521419013)))
    (finish (stop 141 147 false 139 0)))
    (finish (stop 140 143 false 139 0))))
    (finish (stop 270 272 true 139 133))) (fork
    (finish (stop 284 283 true 146 44617102599079872535569570121430682692485189))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 140 1006201345763412314207897082962343620509733))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 278 278 true 143 5878947029198618105123228642412682490675301))
    (finish (stop 139 139 false 139 0))))) (fork (fork (fork
    (finish (stop 274 272 true 141 1496869874356131999396199245042915074899989))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 272 270 true 140 1051213530511235804240545503267051672698965))
    (finish (stop 139 138 false 139 0)))) (fork (fork
    (finish (stop 278 278 true 143 5982067703413671158673558106570568977350709))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 272 270 true 140 828417422269024689301585481792639710789749))
    (finish (stop 139 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 274 true 139 503422307889182942644046209901719934599181))
    (finish (stop 139 138 false 139 0)))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 272 true 140 701159077147898630692174579074985810198605))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 270 270 true 139 476965864511882516332700177498216505278509))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 271 true 140 1061493563645922332867649338391617291157613))
    (finish (stop 139 137 false 139 0))))) (fork (fork (fork
    (finish (stop 270 269 true 139 501829526028700391101022416263422133927965))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 276 273 true 142 3114067341237748820546942582269937847369821))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 754994982331350438495552910256892620570685))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 270 true 140 871122859317602466466238995025326621327485))
    (finish (stop 139 137 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 137 138 false 139 0))
    (finish (stop 269 270 true 139 131))) (fork
    (finish (stop 271 273 true 139 655541988477393347576805073110802018336835)) (fork
    (finish (stop 141 144 false 139 0))
    (finish (stop 276 280 true 141 1577062640038637697687302085045634113008067))))) (fork (fork
    (finish (stop 274 272 true 141 1765060227338447479680133725934078931238947))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 270 269 true 139 546718095493867637747415673842437520883811))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 139 662903814651120037204428678132016445653011))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 274 271 true 141 1443088096137951852234927132984133711560787))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 716485502343838773623435675968218727448627))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 274 271 true 141 1462491077730328398657651140915810801811571))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 273 true 139 601278188369225893782479695238722364342283))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 139))) (fork
    (finish (stop 274 273 true 141 1648774473436642813949321905548996506550347))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 140 801443035009988721677609542691713621950507))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 272 271 true 140 1025276420751769676307607533371923812581483))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 276 274 true 142 2836545800448756067042837826687586755674139))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 544754829181961744822094887673462544924763))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 276 274 true 142 3159954096407108971654462445129559646928955))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 653342144488201849849679246268994965995643))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 275 278 true 142 3155885110747177647217743789764167191880711))
    (finish (stop 139 142 false 139 0)))
    (finish (stop 270 270 true 139 135))) (fork
    (finish (stop 270 269 true 139 489623391483170941781615989740961328529479))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 139 666353628276944517790410164377015247962151))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 271 true 140 964844077228999031902595880292565815132263))
    (finish (stop 139 139 false 139 0))))) (fork (fork (fork
    (finish (stop 274 271 true 141 1830168674263862689952592751192315321647127))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 270 267 true 139 630280787299254312894573124869343965872215))
    (finish (stop 139 138 false 139 0)))) (fork (fork
    (finish (stop 270 267 true 139 613845515705519564629060593419823551086647))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 272 270 true 140 700301111123291357807624942094578979176567))
    (finish (stop 139 138 false 139 0)))))) (fork (fork (fork (fork
    (finish (stop 270 266 true 139 590989422155403485236451582676052807778319))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 628967525096642869606062769051127991238735))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 274 272 true 141 1642188857320812605505128987134980052221999))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 271 true 140 1102148001897003984840412277330291630014575))
    (finish (stop 139 137 false 139 0))))) (fork (fork (fork
    (finish (stop 276 273 true 142 3108206891312814275048719185289259230691359))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 470912034186714933140569932789423504621663))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 274 271 true 141 1698224872019408306341483884622983727153215))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 127))
    (finish (stop 139 137 false 139 0)))))))))).

Theorem result : confirms 445546581992395530695971504563591004024920 0 data=true.
Proof. vm_compute;reflexivity. Qed.
