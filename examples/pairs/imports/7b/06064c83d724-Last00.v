(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 156 156 147 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 264 262 true 139 474250251573708091066224825159429262409792))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 141 1405834714987479414915819201298019985129504))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 271 266 true 142 3091305462349899312968121355194413397049440))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 266 263 true 139 501891995408871779203876722613542746849296))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 276 275 true 144 11317802284105862275899929494836356434624592))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 266 263 true 139 670959782730521177331838126609160095137840))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 278 275 true 145 22454361419547494299135465446990840367939696))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 266 269 true 139 657616322160577042150041809171067672414216))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 273 272 true 142 2861619148370005961901625073678520646893640))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 275 272 true 143 5673467998342222973722926738719527344799784))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 267 265 true 139 677851519887636986888771118128687778627688))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 273 270 true 142 2971829562178548350290090944731298907815960))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 267 264 true 139 517347349984862195896084115420352929071192))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 142 3224999963271547509355138292081001016328248))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 277 273 true 144 11403542680254489787584609844253416302313592))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 266 true 139 132))) (fork
    (finish (stop 271 271 true 140 1078772966069775374315771636625801494921284)) (fork (fork (fork
    (finish (stop 141 145 false 139 0))
    (finish (stop 278 285 true 143 5782064678264868786325320267354326940591300)))
    (finish (stop 140 144 false 139 0)))
    (finish (stop 139 140 false 139 0))))) (fork (fork
    (finish (stop 278 277 true 144 11176728433377619495956001713998109719134244))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 269 true 140 850462060755866516820435857036162686255204))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 140 1040081979582123271237927951474998651125780))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 270 268 true 140 978891993033401751372889568891066761871444))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 513509871898958512740529314547817850601524))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 446195253625080560216349953994906067271796))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 267 264 true 139 657627833175460432432997537397737918021644))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 269 true 139 691776845757857762097372270420556699926604))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 454539147440775419716176155935717220941868))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 274 272 true 142 2999280434282801245275407311809227941478508))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 268 267 true 139 597367840974472592026888669489386125000732))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 629145696962826892336901085822902465462364))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 844493983309382726386752568729178048823356))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 892900930800542528127894969900959786860668))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 133 131 false 139 0))
    (finish (stop 265 262 true 139 130))) (fork
    (finish (stop 272 269 true 142 2909226798867048468807033439408956003844162))
    (finish (stop 135 133 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 140 983399381917412531668019150582404188471330))
    (finish (stop 136 134 false 139 0))) (fork
    (finish (stop 271 268 true 141 1574819374804670193127456603289702857965666))
    (finish (stop 136 134 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 140 963383116358445572050763855654808648155154))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 274 275 true 142 3192246476350825255521409360881779325534290))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 266 true 139 543584865721538233496147339001047967334450))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 895304175016921656026105053065946649854066))
    (finish (stop 137 134 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 273 true 139 640617773015906870612918766040044798964746))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 273 true 139 138))) (fork
    (finish (stop 276 277 true 142 3069276284402664268319236268192199696449610))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 272 272 true 140 1091253271464107148728794692822934126329898))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 270 271 true 139 454132432256395531796564954556086720921706))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 277 276 true 142 2873360945668251359117944662780401527291930))
    (finish (stop 140 141 false 139 0))) (fork
    (finish (stop 271 271 true 139 578213173892196574914863956972247105667162))
    (finish (stop 140 141 false 139 0)))) (fork (fork
    (finish (stop 276 277 true 141 1574524880080359713769022464432178768904250))
    (finish (stop 141 142 false 139 0))) (fork
    (finish (stop 273 274 true 139 575247341279846472484834773863404161466490)) (fork
    (finish (stop 143 146 false 139 0))
    (finish (stop 274 279 true 139 479023232196302249700355230226782552376826)))))))) (fork (fork (fork (fork (fork
    (finish (stop 137 138 false 139 0)) (fork
    (finish (stop 269 271 true 139 134))
    (finish (stop 270 274 true 139 628042954972295232742650300869115590833542)))) (fork
    (finish (stop 273 272 true 141 1814491345781681505783483516472773388009542))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 1058117072876375038513752771091973164498982))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 273 271 true 141 1503297539294019769897989463557572252401766))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 880554763850226222280557736467610852130838))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 277 273 true 143 5890246877724337572836553440902514586157142))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 909202104089854845276236760729980711731254))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 279 278 true 144 11174362506133237732442027046148120411897974))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork
    (finish (stop 269 265 true 139 687590776343616332560771915239824173989902))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 271 true 140 1012956700983113853386466652892615942340686))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 139 615299304026511679933495458674226354978862))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 475460700254777579875588961065215878758510))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 1113106258351577099652567450471135130419230))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 270 true 141 1636199839182524223998513888193404479733854))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 139 487340181209880353594686908996353790050366))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 269 true 140 1001791288215242836436174844279125614526590))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 132 129 false 139 0))
    (finish (stop 264 260 true 139 129))) (fork
    (finish (stop 267 264 true 140 1071332028917807267035915812590279318306881))
    (finish (stop 134 131 false 139 0)))) (fork (fork
    (finish (stop 268 264 true 140 1104444938910551209129574088607091780485153))
    (finish (stop 135 132 false 139 0))) (fork
    (finish (stop 266 263 true 139 638152709432293032141049875188963482796129))
    (finish (stop 135 132 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 274 276 true 143 5657004344766440189717737406131957963685905))
    (finish (stop 136 133 false 139 0)))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 269 266 true 140 979787585071913341653379109811583652462673))
    (finish (stop 136 132 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 140 1059253531388983528346009587771627349737521))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 271 267 true 141 1752773204361821466645876141968073571696753))
    (finish (stop 136 132 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 272 true 140 881968058937983407975926480824125658474505))
    (finish (stop 137 140 false 139 0)))
    (finish (stop 268 268 true 139 137))) (fork
    (finish (stop 270 269 true 140 1119555605475030525274076077670553285034057))
    (finish (stop 137 138 false 139 0)))) (fork (fork
    (finish (stop 268 266 true 139 447702153312824887007493262099803562573865))
    (finish (stop 137 137 false 139 0))) (fork
    (finish (stop 270 268 true 140 1070303136418517750581527147354544517677161))
    (finish (stop 137 137 false 139 0))))) (fork (fork (fork
    (finish (stop 268 265 true 139 694968111872146168067249349003572359987225))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 272 268 true 141 1496382708420607757238355315280534283747417))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 270 267 true 140 1126922024248935640084741964080432315105337))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 272 268 true 141 1396518833843531454053689388899976739815545))
    (finish (stop 137 136 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 136 136 false 139 0))
    (finish (stop 268 267 true 139 133))) (fork (fork (fork
    (finish (stop 270 275 true 139 660608398142794852886526361733616164143173))
    (finish (stop 273 278 true 140 1129470842942934921793686169089805768405573)))
    (finish (stop 140 142 false 139 0)))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 1021382639232399058259541723800270907899941))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 269 true 139 463112154325415260202842620401630345953381))
    (finish (stop 138 137 false 139 0))))) (fork (fork (fork
    (finish (stop 275 272 true 142 3151428676033803156076543095790607785787413))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 271 true 141 1496603861472761083387369226956359742783573))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 277 277 true 143 6002079370149358163526693310297468196356149))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 268 true 139 534158245474143153021632290016018149933173))
    (finish (stop 138 136 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 268 265 true 139 609102802132029822344587499204799158829069))
    (finish (stop 138 136 false 139 0)))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 275 274 true 142 3225787603199127967682313067808038529794125))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 269 269 true 139 474448608043179658733715458047981066911789))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 273 272 true 141 1809316154076769427719184456162102671835245))
    (finish (stop 138 135 false 139 0))))) (fork (fork (fork
    (finish (stop 269 268 true 139 510271664103857321019422504903477970337821))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 268 true 139 583593139468635508841876451313638317228125))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1745103283635296697042530834747194471350333))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 273 271 true 141 1720467647152264871270822015175020077121661))
    (finish (stop 138 135 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 134 132 false 139 0))
    (finish (stop 266 263 true 139 131))) (fork
    (finish (stop 271 269 true 141 1805895480170781127245360015819281077895235))
    (finish (stop 136 134 false 139 0)))) (fork (fork
    (finish (stop 270 267 true 140 907349214839022236991801920797662087479331))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 272 269 true 141 1507955128716543652930146351019046964559971))
    (finish (stop 137 135 false 139 0))))) (fork (fork (fork
    (finish (stop 269 267 true 139 692425033249713440129879514555720044380179))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 269 true 140 1088389864682855322751246235368568093933651))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 1113943675883188290063425983175986711101491))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 271 269 true 140 974717572397095669936870102075335556202611))
    (finish (stop 138 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 273 276 true 141 1657254674865377197964811779638485477402635))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 139))) (fork
    (finish (stop 270 270 true 139 662607607663908589508287496280917768405067))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 276 275 true 142 2920173270433061360272299747973223298367531))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 270 269 true 139 507064871620089573664925931353125664325739))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 139 480152190743920884188891653474714533232667))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 274 271 true 141 1443160612829196380900030408485036015747163))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 276 274 true 142 2878658682627080116758832470689978255409211))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 270 true 140 939179332701790159158913916511680263618683))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 138 139 false 139 0))
    (finish (stop 270 270 true 139 135))) (fork
    (finish (stop 273 274 true 140 1016588269356966468839900111038210981756999))
    (finish (stop 140 141 false 139 0)))) (fork (fork
    (finish (stop 272 273 true 139 519950306293293450550517519009452398739495))
    (finish (stop 141 142 false 139 0))) (fork
    (finish (stop 276 276 true 141 1398969174301788091618263967757183762825319))
    (finish (stop 141 142 false 139 0))))) (fork (fork (fork
    (finish (stop 275 278 true 139 505667329589909539717692414462950055084055))
    (finish (stop 144 147 false 139 0))) (fork
    (finish (stop 276 279 true 139 481525240739727144042168843657588995260503)) (fork (fork (fork
    (finish (stop 148 154 false 139 0))
    (finish (stop 277 286 true 139 534999313931011280076197475065012561841367)))
    (finish (stop 147 153 false 139 0)))
    (finish (stop 146 150 false 139 0))))) (fork (fork
    (finish (stop 278 278 true 141 1606874143116133647551154277862504220590135))
    (finish (stop 143 146 false 139 0))) (fork
    (finish (stop 274 275 true 139 504011354529741261024173945888859934949495))
    (finish (stop 143 146 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 290 296 true 147 89521846886143456351405337231996848673854479))
    (finish (stop 144 151 false 139 0)))
    (finish (stop 275 281 true 139 143))) (fork
    (finish (stop 277 281 true 140 743603322753128878208261802638905664602191))
    (finish (stop 144 149 false 139 0)))) (fork (fork
    (finish (stop 275 279 true 139 525308516609305641854180750946508205981743))
    (finish (stop 144 148 false 139 0))) (fork
    (finish (stop 279 283 true 141 1794543005093381843476351345353724008595567))
    (finish (stop 144 148 false 139 0))))) (fork (fork (fork
    (finish (stop 280 285 true 140 854655853315061339006143157213978083459103))
    (finish (stop 147 153 false 139 0))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 283 301 true 141 1828517160435684155399163318081014464512095))
    (finish (stop 282 299 true 140 891093163984791061391943009127182008049759)))
    (finish (stop 153 169 false 139 0)))
    (finish (stop 152 166 false 139 0)))
    (finish (stop 151 164 false 139 0)))
    (finish (stop 150 159 false 139 0)))
    (finish (stop 149 157 false 139 0)))
    (finish (stop 148 154 false 139 0)))) (fork (fork
    (finish (stop 278 282 true 139 670731383388480144045893055181174595387455))
    (finish (stop 147 153 false 139 0))) (fork
    (finish (stop 281 287 true 140 943007509329650716872876880845287655997567)) (fork
    (finish (stop 149 156 false 139 0))
    (finish (stop 280 288 true 139 696898287454081973172991196020261297061887))))))))))).

Theorem result : confirms 445546581992395530695971504563591004024879 0 data=true.
Proof. vm_compute;reflexivity. Qed.
