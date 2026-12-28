(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 153 153 145 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 264 262 true 139 529261581509361677642431444806053358731328))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 265 262 true 139 577706870519147413347839784834457644564512))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 269 265 true 141 1405699068625189267019845014229623970463840))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork
    (finish (stop 268 265 true 140 900962802728704852101817209924800794853392))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 266 263 true 139 513813354939263227073873224028005999837264))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 266 263 true 139 615794546328719437023398353029687341482032))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 268 265 true 140 929975758058975401654927956426299157774448))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 272 275 true 142 3111077298681129800657224965631906400081928))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 269 268 true 140 919259733693650315963268992797551322202184))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 271 268 true 141 1659438830599888409719325775918610503434280))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 267 265 true 139 505587060857400825164604095609888357482600))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 273 270 true 142 2791175451739085106135142153988413633593368))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 267 264 true 139 540336184421453011861108704764206967160920))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 267 264 true 139 477033778843312365964194076817804115312696))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 267 264 true 139 545132351807343418468326121105692674752632))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 266 true 139 132))) (fork (fork
    (finish (stop 269 272 true 139 523200399208322733836517267767468922765380))
    (finish (stop 270 273 true 139 529705759062227891260571550136144659190596)))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 140 1037599636136510576083503209346878580719652))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 268 268 true 139 577356054728555087894803552106208158548068))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 268 267 true 139 605494817000982637509556339498919223361556))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 270 268 true 140 800804955610420628878651027277705455337556))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 1046327777682604801451742656624637538992180))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 679054730838665262495130490043057951473780))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 269 272 true 140 1001432615766410391152398494730936525701132))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 269 true 139 510575023859895683468156377127010625912908))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 268 268 true 139 461128045873020579915656820172026510573612))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 276 275 true 143 5897614725344460468514186408623996802170988))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 268 267 true 139 546308288133882994064330692755777719894044))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 272 270 true 141 1425214077599663610673527965771465452683356))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 903515788133203097816369796145189367054396))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 451894983271006279479361478669388184813692))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 134 134 false 139 0))
    (finish (stop 266 266 true 139 130))) (fork
    (finish (stop 267 266 true 139 561983275939797199215419569619083611603010))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 268 267 true 139 611658020023787313033084196752316799385634))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 270 269 true 140 923798608886353167182475306982696024014946))
    (finish (stop 137 135 false 139 0))))) (fork (fork (fork
    (finish (stop 270 270 true 139 621679592668866656032697277519312013754386))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 276 278 true 142 2972269121865744607711506143659829586034770))
    (finish (stop 139 139 false 139 0)))) (fork (fork (fork
    (finish (stop 274 280 true 140 892812438092862537807445332636757395505202))
    (finish (stop 273 275 true 139 478573347824472720974481533842760553669426)))
    (finish (stop 141 142 false 139 0))) (fork
    (finish (stop 271 271 true 139 537860145442404143727669392678898909577330))
    (finish (stop 140 141 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 268 272 true 139 539184320518830571182066728689039126818826))
    (finish (stop 138 142 false 139 0)))
    (finish (stop 269 270 true 139 138))) (fork
    (finish (stop 269 269 true 139 547772515853217762796443690865512606072906))
    (finish (stop 138 140 false 139 0)))) (fork (fork
    (finish (stop 269 268 true 139 454048890173733573520992885658352456040490))
    (finish (stop 138 139 false 139 0))) (fork
    (finish (stop 269 268 true 139 637276741854958976241485094064696334483562))
    (finish (stop 138 139 false 139 0))))) (fork (fork (fork
    (finish (stop 269 267 true 139 643889789498291878235180005195534877851674))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 269 true 140 710733889354257478314907525707831806263386))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 139 579304532046546323050098514700617193095226))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 269 267 true 139 515868068252142710610475904866560608567418))
    (finish (stop 138 138 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 270 274 true 140 701086526045600844334234650047245943142918))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 269 true 139 134))) (fork
    (finish (stop 269 268 true 139 508906481055858114762835122731178788913222))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 960881648938450556600921491982048525549606))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 275 273 true 142 3007648030958352890659303162128867459596390))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 269 266 true 139 586595503977682201005286294108312736628758))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 281 280 true 145 22412077567145468469954761890700348513845334))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 1026354301253944354033665709302910065573942))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 273 270 true 141 1401793210530806000237371695315169147093110))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 272 275 true 141 1674988859303105860921398743016870333644814))
    (finish (stop 138 137 false 139 0)))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 275 274 true 142 2948306085488740160090862146919985749950542))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 273 271 true 141 1779403608259206384092606109789237406597166))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 271 true 141 1668791250360134696879940708092501121040494))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 273 270 true 141 1692505154065454394892861848681272068538398))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 275 272 true 142 2898382151179647225634355099208366954643550))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 139 535188694081757097419584136312712031371326))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 273 270 true 141 1742245718635204932932477990050653242654846))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 134 133 false 139 0))
    (finish (stop 266 265 true 139 129))) (fork
    (finish (stop 269 268 true 140 1072765278058602107510434556632101000577089))
    (finish (stop 136 134 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 1088988122489497324053763730553727447203873))
    (finish (stop 137 137 false 139 0))) (fork
    (finish (stop 274 273 true 142 3065733844587515245283797626913596593143905))
    (finish (stop 137 137 false 139 0))))) (fork (fork (fork
    (finish (stop 269 268 true 139 640601637642442404372309968703994725400593))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 268 true 139 554858875279270445863085724882627054272593))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 277 277 true 143 5671500671185530000651270696232760517853233))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 269 268 true 139 665459386897777142947070351430510587150449))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 275 true 139 569270128985745806107666465073002053518345))
    (finish (stop 140 144 false 139 0)))
    (finish (stop 271 274 true 139 137))) (fork
    (finish (stop 271 273 true 139 587116589180297452144814093324090681065545))
    (finish (stop 140 142 false 139 0)))) (fork (fork
    (finish (stop 271 272 true 139 681348944435412123024227407225886301225001))
    (finish (stop 140 141 false 139 0))) (fork
    (finish (stop 271 272 true 139 677974416361981647723910806446304089079913))
    (finish (stop 140 141 false 139 0))))) (fork (fork (fork
    (finish (stop 272 272 true 139 575899493937356828289413320013943257694233))
    (finish (stop 141 143 false 139 0))) (fork
    (finish (stop 272 272 true 139 523503957528663681471710360861215301828697))
    (finish (stop 141 143 false 139 0)))) (fork (fork
    (finish (stop 275 277 true 140 757905312076618343915671604381388795543609))
    (finish (stop 142 144 false 139 0))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 282 298 true 143 6009290230794078858362410041233156289331321))
    (finish (stop 277 292 true 140 891093163984791061391943009127182008049785)))
    (finish (stop 148 160 false 139 0)))
    (finish (stop 147 158 false 139 0)))
    (finish (stop 146 155 false 139 0)))
    (finish (stop 145 153 false 139 0)))
    (finish (stop 144 148 false 139 0)))
    (finish (stop 143 146 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 138 141 false 139 0)) (fork
    (finish (stop 140 143 false 139 0))
    (finish (stop 270 276 true 139 617363345468060689505972724613477300901637))))
    (finish (stop 270 272 true 139 133))) (fork
    (finish (stop 274 274 true 141 1492710184603043859304220988637669079646277))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 274 273 true 141 1772123787541219047981959395323425264238629))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 271 true 140 914316521549417200304268695164729685966949))
    (finish (stop 139 139 false 139 0))))) (fork (fork (fork
    (finish (stop 270 269 true 139 461779885998931233892709963161323062689813))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 274 272 true 141 1626513314088629770449909684943847499497557))
    (finish (stop 139 138 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 904066519874883161692563062763826471501877))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 272 270 true 140 1101579092314808040846809447908491642536053))
    (finish (stop 139 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 273 277 true 141 1511669174382404109877052560361584321757197))
    (finish (stop 139 138 false 139 0)))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 278 278 true 143 5710468263685245956547127194716992765427789))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 140 1073507447915950757826111971745143967449133))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 274 273 true 141 1538047720080732479163185793739796288372845))
    (finish (stop 139 137 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 140 758736097514235270610474928943479794958365))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 269 true 139 615455299380030898012119719464539460206685))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 278 276 true 143 5864493695519189722349053322129456697966653))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 269 true 139 522673715590561479879743397015195972796541))
    (finish (stop 139 137 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 136 136 false 139 0))
    (finish (stop 268 268 true 139 131))) (fork
    (finish (stop 269 269 true 139 507112811239489985217667656062824821555267))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 276 278 true 141 1556647636260786001846593619415152338141219)) (fork
    (finish (stop 142 144 false 139 0))
    (finish (stop 273 276 true 139 615808473267720412634414111579935440125859)))) (fork
    (finish (stop 271 272 true 139 450473726113274669760896098438489686671459))
    (finish (stop 140 141 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 139 589852213121151245258150423175066701266963))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 593189535737908066796921384693314088861779))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 994695140355380119714665440431193624412211))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 514070952001841504350309957721061582700659))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 277 280 true 143 5764608161605490766618942952507380663312395))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 139))) (fork
    (finish (stop 270 270 true 139 573775289194363421465409163648746374824011))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 276 275 true 142 3057310473409867552084448713773721038356523))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 280 278 true 144 11269357404848626608165317719225909953691755))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 139 491491426803153502606498437807354461290523))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 270 true 140 1082845400960994996895965300472482474491995))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 274 271 true 141 1471445082035653055326274340249135493414971))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 270 true 140 781288314450474712111908098663339813503099))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 271 275 true 140 770681452091619873986218305606143272242183))
    (finish (stop 139 142 false 139 0)))
    (finish (stop 270 270 true 139 135))) (fork
    (finish (stop 272 272 true 140 808740527035923651168755275255664754032711))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 140 1131046464764848529099212596917523028377639))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 649901889550939287642671423846639936208999))
    (finish (stop 139 139 false 139 0))))) (fork (fork (fork
    (finish (stop 270 267 true 139 669042566010638829313885991264388728750103))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 276 273 true 142 3123413849782397526737105525888630550167639))
    (finish (stop 139 138 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 959771715699432457445919579516189670375479))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 270 267 true 139 621015319630712695820658658562976985907319))
    (finish (stop 139 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 275 278 true 142 3176279329271522460747477745399161110921231))
    (finish (stop 139 138 false 139 0)))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 272 true 140 1067056002361519474366534720717218406989903))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 276 274 true 142 3126832506338597337251177739212531540426799))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 271 true 140 899018038037144710974998289992369932599407))
    (finish (stop 139 137 false 139 0))))) (fork (fork (fork
    (finish (stop 270 266 true 139 520828142440967887578962354662461317054495))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 276 273 true 142 2879085960883925428969613234233576167309407))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 817780382832567499004564109359114725883967))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 127))
    (finish (stop 139 137 false 139 0)))))))))).

Theorem result : confirms 445546581992395530695971504563591004024892 0 data=true.
Proof. vm_compute;reflexivity. Qed.
