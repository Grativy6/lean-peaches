(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 151 151 146 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 131 128 false 139 0))
    (finish (stop 263 259 true 139 128))) (fork
    (finish (stop 266 263 true 140 928743881418033209742152154537048624070720))
    (finish (stop 133 130 false 139 0)))) (fork (fork
    (finish (stop 277 273 true 145 22737604121785116080149044699629079794548768))
    (finish (stop 134 131 false 139 0))) (fork
    (finish (stop 265 262 true 139 518197735188147247562989260024892268478560))
    (finish (stop 134 131 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 271 267 true 142 2858516116970534553040073716526011374370832))
    (finish (stop 135 132 false 139 0)))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 268 265 true 140 867048404687255388373202029104294782828624))
    (finish (stop 135 131 false 139 0)))) (fork (fork
    (finish (stop 268 265 true 140 730812406545842971358034980542800887545904))
    (finish (stop 135 131 false 139 0))) (fork
    (finish (stop 266 263 true 139 633387773815478692765647294680066433220720))
    (finish (stop 135 131 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 270 272 true 141 1809345787684110798106489663937011147788296))
    (finish (stop 136 139 false 139 0)))
    (finish (stop 267 267 true 139 136))) (fork
    (finish (stop 269 268 true 140 719081635256165118158684095553563141341256))
    (finish (stop 136 137 false 139 0)))) (fork (fork
    (finish (stop 275 272 true 143 5732648869720431624490729352316112227794984))
    (finish (stop 136 136 false 139 0))) (fork
    (finish (stop 275 272 true 143 5952053984833391892964829821047264405094504))
    (finish (stop 136 136 false 139 0))))) (fork (fork (fork
    (finish (stop 271 267 true 141 1508629138432251196166839595822516136837144))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 267 264 true 139 572978286162964349860138140812913443602520))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 267 264 true 139 527785861745084684841672614611141596807224))
    (finish (stop 136 135 false 139 0))) (fork
    (finish (stop 271 267 true 141 1780357343730350040840375946083011282337912))
    (finish (stop 136 135 false 139 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 135 135 false 139 0))
    (finish (stop 267 266 true 139 132))) (fork
    (finish (stop 269 270 true 139 623912331987588241110824837568974171406404)) (fork (fork
    (finish (stop 140 144 false 139 0))
    (finish (stop 270 275 true 139 578898471102074046113169482671143512315588)))
    (finish (stop 139 140 false 139 0))))) (fork (fork
    (finish (stop 268 268 true 139 471648570025088994203570470764796706816036))
    (finish (stop 137 136 false 139 0))) (fork
    (finish (stop 270 269 true 140 971665109667528193524553435084980679082084))
    (finish (stop 137 136 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 141 1492658606453448107730462973759463666745364))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 270 268 true 140 1086510024095663673086545803093055411060820))
    (finish (stop 137 135 false 139 0)))) (fork (fork
    (finish (stop 270 268 true 140 1122790091214080809024649612106120336244788))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 272 270 true 141 1678549113077191764302927555722019130572916))
    (finish (stop 137 135 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 273 275 true 142 3214048765102318222507063097512980052672524))
    (finish (stop 137 135 false 139 0)))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 270 true 140 961229651021792518848305026538694623887436))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 140 795268744257326834257425749918514484871212))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 268 true 139 671641792459672259786430071043757004816492))
    (finish (stop 137 134 false 139 0))))) (fork (fork (fork
    (finish (stop 268 267 true 139 679791704080106424587842557058152721809436))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 270 268 true 140 763949349994924865638391783129053690593372))
    (finish (stop 137 134 false 139 0)))) (fork (fork
    (finish (stop 274 271 true 142 2808879671826536567690788205376543725191228))
    (finish (stop 137 134 false 139 0))) (fork
    (finish (stop 268 267 true 139 653342144488201849849679246268994965995644))
    (finish (stop 137 134 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 134 134 false 139 0))
    (finish (stop 266 266 true 139 130))) (fork
    (finish (stop 271 269 true 141 1770635291322557100271019021128394690527298))
    (finish (stop 136 135 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 140 986961573651685907467098407023948255461410))
    (finish (stop 137 135 false 139 0))) (fork
    (finish (stop 268 267 true 139 479458518794303803331764456817001498673250))
    (finish (stop 137 135 false 139 0))))) (fork (fork (fork (fork
    (finish (stop 274 283 true 140 925654346983094485863567606348281190350866)) (fork (fork (fork
    (finish (stop 145 150 false 139 0))
    (finish (stop 275 289 true 140 975631006291248278132897752561280654526738)))
    (finish (stop 144 149 false 139 0)))
    (finish (stop 143 147 false 139 0))))
    (finish (stop 141 142 false 139 0))) (fork
    (finish (stop 271 271 true 139 607249098802518387388756795392586766352466))
    (finish (stop 140 141 false 139 0)))) (fork (fork
    (finish (stop 270 270 true 139 465233265484387949299702857531093332000818))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 270 true 139 512186106703818493642532359309584054091890))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 268 272 true 139 633102513084540098425086470916499424108554))
    (finish (stop 138 142 false 139 0)))
    (finish (stop 269 270 true 139 138))) (fork
    (finish (stop 273 272 true 141 1751757386633813256651966779672213044854858))
    (finish (stop 138 140 false 139 0)))) (fork (fork
    (finish (stop 283 282 true 146 44882103878333891438077079063574918536888362))
    (finish (stop 138 139 false 139 0))) (fork
    (finish (stop 279 277 true 144 11585144342879491959136610687711125637693546))
    (finish (stop 138 139 false 139 0))))) (fork (fork (fork
    (finish (stop 269 267 true 139 602678752713834003480150516837628887695386))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 269 true 140 931913012597621658788017503337915172782170))
    (finish (stop 138 138 false 139 0)))) (fork (fork
    (finish (stop 269 267 true 139 589318500314402189351097582544705158119482))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 273 270 true 141 1557132111030214408808402203607771335622778))
    (finish (stop 138 138 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 270 274 true 140 943916649765816576332520491933416569674758))
    (finish (stop 138 141 false 139 0)))
    (finish (stop 269 269 true 139 134))) (fork
    (finish (stop 273 272 true 141 1765795042382741376935962288031937385726022))
    (finish (stop 138 139 false 139 0)))) (fork (fork
    (finish (stop 271 270 true 140 791101463560716833040284888049032194162726))
    (finish (stop 138 138 false 139 0))) (fork
    (finish (stop 271 270 true 140 823958262150024403729720605953616504684646))
    (finish (stop 138 138 false 139 0))))) (fork (fork (fork
    (finish (stop 273 270 true 141 1679099030284472121410377216136949478195222))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 271 269 true 140 959999145016197571314875022076119720394838))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 271 269 true 140 832236770260407398582679078433270051897398))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 275 272 true 142 3033957583467087340239447999861645373341814))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 272 275 true 141 1757036403898703020711260208633330951520270))
    (finish (stop 138 137 false 139 0)))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 525298649783267382840048027859417743491150))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 277 274 true 143 5754807853715565354279349382429281479557166))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 513556540767472741907496184388733089349742))
    (finish (stop 138 136 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 1023743328717991255948071646545244602761246))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 269 265 true 139 694865411192390806785141122834745293537374))
    (finish (stop 138 136 false 139 0)))) (fork (fork
    (finish (stop 269 265 true 139 445905985039792206594989157378548345864254))
    (finish (stop 138 136 false 139 0))) (fork
    (finish (stop 283 279 true 146 44949939540788287269657932143306853660491902))
    (finish (stop 138 136 false 139 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 134 133 false 139 0))
    (finish (stop 266 265 true 139 129))) (fork
    (finish (stop 267 266 true 139 547116303659161619428326565076330260463681))
    (finish (stop 136 134 false 139 0)))) (fork (fork
    (finish (stop 268 266 true 139 463104451279249042246260305856519259291681))
    (finish (stop 137 137 false 139 0))) (fork
    (finish (stop 268 266 true 139 660745628505911844783334928192370454298721))
    (finish (stop 137 137 false 139 0))))) (fork (fork (fork
    (finish (stop 271 269 true 140 1120008347603206329989653354365529051103249))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 277 278 true 143 5744226001743390361668636904994208225427537))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 269 268 true 139 488741796334319579613238520720789426143281))
    (finish (stop 138 137 false 139 0))) (fork
    (finish (stop 273 274 true 141 1398012886110793699494833268035731847118961))
    (finish (stop 138 137 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 275 281 true 141 1807464050719602333527862260045863302108169))
    (finish (stop 141 147 false 139 0)))
    (finish (stop 272 275 true 139 137))) (fork
    (finish (stop 272 274 true 139 636073057743332089640246275679919020179529))
    (finish (stop 141 145 false 139 0)))) (fork (fork
    (finish (stop 281 285 true 143 5604404554143440717543487113707716972904489))
    (finish (stop 142 145 false 139 0))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 274 290 true 139 491520477095221459809002611748583554154601))
    (finish (stop 277 293 true 140 891093163984791061391943009127182008049769)))
    (finish (stop 148 161 false 139 0)))
    (finish (stop 147 159 false 139 0)))
    (finish (stop 146 156 false 139 0)))
    (finish (stop 145 154 false 139 0)))
    (finish (stop 144 149 false 139 0)))
    (finish (stop 143 147 false 139 0))))) (fork (fork (fork
    (finish (stop 271 271 true 139 607250937471640022261467016030860297109529))
    (finish (stop 140 140 false 139 0))) (fork
    (finish (stop 271 271 true 139 478342224573837540272418052723338131800153))
    (finish (stop 140 140 false 139 0)))) (fork (fork
    (finish (stop 271 271 true 139 524323211650945632132415391267871996772409))
    (finish (stop 140 140 false 139 0))) (fork
    (finish (stop 275 275 true 141 1543520816353376870269867219310500607164537))
    (finish (stop 140 140 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 275 278 true 142 3139170397547911882879711160067891777532421))
    (finish (stop 139 142 false 139 0)))
    (finish (stop 270 272 true 139 133))) (fork
    (finish (stop 272 272 true 140 1017094452767878951642029171087218518786117))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 140 793675682376167113133814933269814785867813))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 271 true 140 701791308110136141139254637336809640558693))
    (finish (stop 139 139 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 140 1017736400071586011303131038605262024867861))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 276 273 true 142 2999616676445782039097993905923161910673493))
    (finish (stop 139 138 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 902432693586517878982386465805706318577717))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 270 269 true 139 524715409792087110660523644659786582065269))
    (finish (stop 139 138 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 273 277 true 141 1625572394370498125580392618718813782409229))
    (finish (stop 139 138 false 139 0)))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 272 true 140 1096782172473381967173854922725892496031821))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 276 274 true 142 2950622343854593757729062299201906669518893))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 271 true 140 759918980576238512081170044458742853927021))
    (finish (stop 139 137 false 139 0))))) (fork (fork (fork
    (finish (stop 278 276 true 143 5785574945784675312505510594420615149518877))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 270 true 140 918783355416678979467380119326540699795549))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 139 646723627820861722312271823875741247864893))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 269 true 139 522673715590561479879743397015195972796541))
    (finish (stop 139 137 false 139 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 136 136 false 139 0))
    (finish (stop 268 268 true 139 131))) (fork
    (finish (stop 279 279 true 144 11512268554911274694225649470715511191896131))
    (finish (stop 138 137 false 139 0)))) (fork (fork
    (finish (stop 271 272 true 139 631052340938415781929651169997698992439331))
    (finish (stop 140 141 false 139 0))) (fork (fork
    (finish (stop 278 281 true 142 2970062368477470884119120518835021084098659))
    (finish (stop 273 276 true 139 692350220275673997651752216543788743026019)))
    (finish (stop 141 143 false 139 0))))) (fork (fork (fork
    (finish (stop 274 271 true 141 1820641798308294564607382924274643123568659))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 569437219771070072378299121069043413418067))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 873406482661031437518274885388091365785651))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 556010753724847169972170878087027014762611))
    (finish (stop 139 139 false 139 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 277 280 true 143 5966676116042370547712667220381670891896843))
    (finish (stop 139 143 false 139 0)))
    (finish (stop 270 271 true 139 139))) (fork
    (finish (stop 270 270 true 139 453071735445160679850180998038261608742987))
    (finish (stop 139 141 false 139 0)))) (fork (fork
    (finish (stop 270 269 true 139 683602910809510273949216852901311618744363))
    (finish (stop 139 140 false 139 0))) (fork
    (finish (stop 272 271 true 140 895634903557622890406731931560132653088875))
    (finish (stop 139 140 false 139 0))))) (fork (fork (fork
    (finish (stop 270 268 true 139 480895661956211868557769360765919225184283))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 272 270 true 140 736926648257629792178086684373311423512667))
    (finish (stop 139 139 false 139 0)))) (fork (fork
    (finish (stop 272 270 true 140 922683334915026595941159025165193508290619))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 274 271 true 141 1459130789356984131330950316667422090723451))
    (finish (stop 139 139 false 139 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 271 275 true 140 935537732741248906512760598505129480382471))
    (finish (stop 139 142 false 139 0)))
    (finish (stop 270 270 true 139 135))) (fork
    (finish (stop 270 269 true 139 504848848723410520445061804195241858695239))
    (finish (stop 139 140 false 139 0)))) (fork (fork
    (finish (stop 274 272 true 141 1744608865194995533479797100846845240803367))
    (finish (stop 139 139 false 139 0))) (fork
    (finish (stop 270 268 true 139 468316089392839939989075741055216368222311))
    (finish (stop 139 139 false 139 0))))) (fork (fork (fork
    (finish (stop 272 270 true 140 799027660242636913726821169488154347962391))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 272 270 true 140 841314502654063662654641107106744246468695))
    (finish (stop 139 138 false 139 0)))) (fork (fork
    (finish (stop 278 274 true 143 5953901413035510806829725537755731897352247))
    (finish (stop 139 138 false 139 0))) (fork
    (finish (stop 270 267 true 139 541729528138134033833692375031374992638071))
    (finish (stop 139 138 false 139 0)))))) (fork (fork (fork (fork
    (finish (stop 270 266 true 139 521671400075124618096168979141626885046287))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 278 276 true 143 5638770009753487834856794383158526401839183))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 272 271 true 140 745196324246152798313360765701032725446703))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 272 271 true 140 755147716685368556555381829015866557071471))
    (finish (stop 139 137 false 139 0))))) (fork (fork (fork
    (finish (stop 276 273 true 142 3053499223652441474967598203210168363122719))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 278 274 true 143 5995127206628405691355794809489603885531231))
    (finish (stop 139 137 false 139 0)))) (fork (fork
    (finish (stop 274 271 true 141 1681504221526762730584703651110351812952127))
    (finish (stop 139 137 false 139 0))) (fork
    (finish (stop 270 266 true 139 127))
    (finish (stop 139 137 false 139 0)))))))))).

Theorem result : confirms 445546581992395530695971504563591004024884 0 data=true.
Proof. vm_compute;reflexivity. Qed.
