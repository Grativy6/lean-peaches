(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 155 155 146 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 264 262 true 139 531419925335210740377013081966685729062976))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 265 262 true 139 533596642100059571446895880991849435889696))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 267 263 true 140 794150436790226507924713562990390907240544))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 266 263 true 139 685944204728091750309697451965791358418960))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 270 266 true 141 1762215439782782545094795877918637681541200))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 266 263 true 139 630904092732440940432929337011330304966704))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 268 265 true 140 852965604895180515642372990581897114419312))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 266 269 true 139 579214977796689408287816641157917521397768))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 275 273 true 143 5986267722635558704551810860587205653430344))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 267 265 true 139 695118198038727587466419435207100232368168))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 267 265 true 139 594290328854178445414541281553650007670888))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 140 909186442388555922661268570839259497365528))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 275 271 true 143 5842217913561613084774439308539782915686488))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 267 264 true 139 563309765964682942058871870358533433196600))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 271 267 true 141 1545562510554902501050647466955091216433272))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 136 138 false 139 0)) (fork (fork
    (finish (stop 270 275 true 140 1045347431181122959759486794030391945592964))
    (finish (stop 275 278 true 142 2797309769471868619551093833293021090099844)))
    (finish (stop 138 141 false 139 0)))) (fork
    (finish (stop 270 270 true 140 830124168182339027115107026110606550761540))
    (finish (stop 137 137 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 141 1826021292655517908565948408586880877068324))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 268 268 true 139 606579553765487665656911841646142262607972))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 268 267 true 139 657518841016113135662597917042415276916756))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 270 268 true 140 1071721084521097925003871756707167970787412))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 141 1795183954006220789109745376743828127481908))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 270 268 true 140 1012807929844308219190801597194729110372468))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 272 true 140 959128819067840278495800651169057484505100))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 270 true 140 1058805559952078247016242019260921808945228))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 497298411460999415524257367184806898565164))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 269 true 140 898361731714225908762752035256356512465004))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 141 1793453049766603927937665622666810924990492))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 964193874988521291876996229389589552300124))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 457208244392609543144638662438512310091836))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 958235145249362713112862894527859283460220))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 133 131 false 139 0))
    (finish (stop 265 262 true 139 130))) (fork
    (finish (stop 268 266 true 140 973402888242176437235953347656018972115010))
    (finish (stop 135 133 false 139 0)))) (fork (fork
    (finish (stop 273 269 true 142 2873402543935882353269143738548499465109538))
    (finish (stop 136 134 false 139 0))) (fork
    (finish (stop 267 265 true 139 671247871232313504115363525535574238691426))
    (finish (stop 136 134 false 139 0))))) (fork (fork (fork
    (finish (stop 268 266 true 139 604627674815707171647317493778849169670162))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 274 275 true 142 3021669587636834995982174739632292272013394))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 1130136054920042773918889945205737225453618))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 1111080414028678619506325860775375545565298))
    (finish (stop 137 134 false 139 0)))))) (fork (fork (fork (fork
    (finish (stop 141 146 false 139 0)) (fork (fork (fork (fork
    (finish (stop 275 290 true 139 544451787073501541541399371890829138329738))
    (finish (stop 278 293 true 140 1110356061925145077497573753151585878243466)))
    (finish (stop 147 160 false 139 0)))
    (finish (stop 278 289 true 140 857517247355267446346207647073758951408266)))
    (finish (stop 144 152 false 139 0)))) (fork
    (finish (stop 274 278 true 140 739222310132944757491615608094102556508234))
    (finish (stop 141 144 false 139 0)))) (fork (fork
    (finish (stop 273 273 true 140 927991913755612053781663028123650282749994))
    (finish (stop 140 142 false 139 0))) (fork
    (finish (stop 271 272 true 139 571896578175089187299418488810531404644458))
    (finish (stop 140 142 false 139 0))))) (fork (fork (fork
    (finish (stop 272 271 true 140 853890185027165736881527003491756343820314))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 271 true 140 866403981164717488321818302645743663448154))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 276 275 true 142 2919263161838050489690509744530608464330810))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 271 true 140 817698527711015127702489181658539012128890))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 137 139 false 139 0)) (fork
    (finish (stop 139 142 false 139 0))
    (finish (stop 271 276 true 140 1043927653521136624317613211492089509006086))))
    (finish (stop 269 269 true 139 134))) (fork
    (finish (stop 273 272 true 141 1774923849255408951512599627543940090036294))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1403799471787293314997601484756510033575974))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 270 true 140 1039005693499752628565811080474162997756006))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 139 622529626684665801536863438545896773517334))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 1044183344222952750982670106926526557585494))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 141 1666894496950927768603024242555685286445110))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 854193811563285777908936108305596152807542))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork
    (finish (stop 269 265 true 139 554876479954628329943912158487740898738190))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 635454129609848438051193998316585795715150))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 139 565653721265850883692540476235157453406254))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 271 270 true 140 1003735284159078275900296662104785618468974))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 273 270 true 141 1783274836685042832457591908279736126668830))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 275 272 true 142 3216603790450348897665753842271898799439966))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 141 1674675965800648349641262146152198790185022))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 522673715590561479879743397015195972796542))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 132 129 false 139 0))
    (finish (stop 264 260 true 139 129))) (fork
    (finish (stop 267 264 true 140 1046926655460494234882142627956938965516353))
    (finish (stop 134 131 false 139 0)))) (fork (fork
    (finish (stop 268 264 true 140 905034503114731465386518773657747029229601))
    (finish (stop 135 132 false 139 0))) (fork
    (finish (stop 266 263 true 139 690605561972129950997074905909397991456865))
    (finish (stop 135 132 false 139 0))))) (fork (fork (fork
    (finish (stop 267 264 true 139 637539633998345974983394748166621799383057))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 269 266 true 140 835753788164722450925012370420770535374929))
    (finish (stop 136 132 false 139 0)))) (fork (fork
    (finish (stop 269 266 true 140 844886561701192423852557647866909725556785))
    (finish (stop 136 132 false 139 0))) (fork
    (finish (stop 277 275 true 144 11249485155543018037915058605966924365955185))
    (finish (stop 136 132 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 272 true 140 1088208782539887808157532428463192761018377))
    (finish (stop 137 140 false 139 0)))
    (finish (stop 268 268 true 139 137))) (fork
    (finish (stop 274 273 true 142 3020629499470122814314766538730195096961097))
    (finish (stop 137 138 false 139 0)))) (fork (fork
    (finish (stop 274 272 true 142 2978109404835004564837931779508201504899113))
    (finish (stop 137 137 false 139 0))) (fork
    (finish (stop 272 269 true 141 1454570301564789538597914668192534154444905))
    (finish (stop 137 137 false 139 0))))) (fork (fork (fork
    (finish (stop 276 272 true 143 5639023339066428573090106213033700698882073))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 272 268 true 141 1466037071611646795961559715595271270301785))
    (finish (stop 137 136 false 139 0)))) (fork (fork
    (finish (stop 276 272 true 143 6010649830165942741934921425076523615911993))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 268 265 true 139 606383177853112341891733550443410952814713))
    (finish (stop 137 136 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 137 139 false 139 0)) (fork
    (finish (stop 269 273 true 139 133))
    (finish (stop 272 274 true 140 1126404183116426844108983876402928535892869)))) (fork
    (finish (stop 269 270 true 139 490678909027396470466524258090575927967813))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 277 277 true 143 5981098091862204387178562534011704895864869))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 273 272 true 141 1580826388635165924219858647526398477992037))
    (finish (stop 138 137 false 139 0))))) (fork (fork (fork
    (finish (stop 269 268 true 139 485188910377884539201793409749677514948629))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 271 true 141 1799928076019267406600308949697511058047061))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1659814409680379683241181624282876928327733))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 268 true 139 514209191713403135601091953655330738536565))
    (finish (stop 138 136 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 268 265 true 139 623924020408635877289171617448177951637517))
    (finish (stop 138 136 false 139 0)))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 270 true 139 682620715314265974346475234453341075406925))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 269 269 true 139 690444382190536546099112307328906185146413))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 269 true 139 671267780932358279082691762332170622861421))
    (finish (stop 138 135 false 139 0))))) (fork (fork (fork
    (finish (stop 269 268 true 139 567569050746594945661593918521032908472349))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 273 271 true 141 1793597077917803356763110838786250913087581))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 269 268 true 139 449845890842488878726299989312401485856829))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 283 279 true 146 45037051826720047516304556042809386322624637))
    (finish (stop 138 135 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 134 132 false 139 0))
    (finish (stop 266 263 true 139 131))) (fork
    (finish (stop 267 266 true 139 693969958125183539347656872868974790967363))
    (finish (stop 136 134 false 139 0)))) (fork (fork
    (finish (stop 274 270 true 142 2921361545822248645402141703633266429394979))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 272 269 true 141 1604225018966363065325920289074553961840739))
    (finish (stop 137 135 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 1071715065240272307902006678339034964557843))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 273 270 true 141 1693991242587938405233153591149586905301075))
    (finish (stop 138 135 false 139 0)))) (fork (fork
    (finish (stop 273 270 true 141 1519313287669534157724086449082146530263091))
    (finish (stop 138 135 false 139 0))) (fork
    (finish (stop 269 267 true 139 522253679543893446463905793984147383910515))
    (finish (stop 138 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 271 275 true 140 1097396990009960803902908932974690492811275))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 139))) (fork
    (finish (stop 276 276 true 142 2839073810514435212346214366037398668705867))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 274 272 true 141 1731055626014100031542227324597825378975787))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 274 272 true 141 1652787064906853948889486930439923994460267))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 139 537595504965204713791340756190384149757979))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 270 true 140 936726952863251963246759605952252309667931))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 139 677502591592127475705863854465300081672251))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 565549293822599726276128597551598767439995))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 139 142 false 139 0))
    (finish (stop 271 274 true 139 135))) (fork
    (finish (stop 272 274 true 139 527907518394226242596950091341159752269895))
    (finish (stop 141 143 false 139 0)))) (fork (fork
    (finish (stop 275 277 true 140 794609390532577063832893981289401817235495))
    (finish (stop 142 143 false 139 0))) (fork
    (finish (stop 279 282 true 142 2915128192577527029498073048034996316536935))
    (finish (stop 142 143 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 282 293 true 141 1430694768292998710392685381253023894896663)) (fork
    (finish (stop 149 157 false 139 0))
    (finish (stop 281 295 true 140 904153763031701495636577091280500443380503))))
    (finish (stop 147 153 false 139 0))) (fork
    (finish (stop 281 288 true 141 1722959540492363604170158453319268319625303))
    (finish (stop 146 150 false 139 0)))) (fork (fork
    (finish (stop 279 286 true 140 736535524064130971911631423886281234448439))
    (finish (stop 146 150 false 139 0))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 280 299 true 140 733621310638864819454053098766814360371319))
    (finish (stop 281 300 true 140 891093163984791061391943009127182008049783)))
    (finish (stop 152 169 false 139 0)))
    (finish (stop 151 167 false 139 0)))
    (finish (stop 150 160 false 139 0)))
    (finish (stop 149 158 false 139 0)))
    (finish (stop 148 155 false 139 0)))
    (finish (stop 147 153 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 275 282 true 140 996722086080064051779689853958567630626831))
    (finish (stop 143 150 false 139 0)))
    (finish (stop 274 278 true 139 143))) (fork
    (finish (stop 274 277 true 139 454873421274124139495629713402429981065295))
    (finish (stop 143 148 false 139 0)))) (fork (fork
    (finish (stop 274 276 true 139 447201455791857282906623263493821237821487))
    (finish (stop 143 147 false 139 0))) (fork
    (finish (stop 282 283 true 143 5868475098452239464798041952540736652050543))
    (finish (stop 143 147 false 139 0))))) (fork (fork (fork
    (finish (stop 279 282 true 141 1412634255693807100230647963193505386332191))
    (finish (stop 144 147 false 139 0))) (fork
    (finish (stop 279 282 true 141 1727622144087207757958299060678937020465247))
    (finish (stop 144 147 false 139 0)))) (fork (fork
    (finish (stop 276 279 true 139 673225465822557154756424550687934263590975))
    (finish (stop 145 149 false 139 0))) (fork
    (finish (stop 279 284 true 140 1024930489165866651951684317584485852905599)) (fork
    (finish (stop 147 153 false 139 0))
    (finish (stop 278 283 true 139 696898287454081973172991196020261297061887))))))))))).

Theorem result : confirms 445546581992395530695971504563591004024891 0 data=true.
Proof. vm_compute;reflexivity. Qed.
