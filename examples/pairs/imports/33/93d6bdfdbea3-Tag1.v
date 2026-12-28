(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 271 536 147 (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 129 127 false 137 0))
    (finish (stop 259 256 true 137 128))) (fork
    (finish (stop 260 258 true 137 173588954675702833323735048229127073038400))
    (finish (stop 131 128 false 137 0)))) (fork (fork
    (finish (stop 263 259 true 138 188473470460322288987024378624246630318112))
    (finish (stop 132 130 false 137 0))) (fork
    (finish (stop 261 258 true 137 143729055504701658339607212112342346104928))
    (finish (stop 132 130 false 137 0))))) (fork (fork (fork
    (finish (stop 262 259 true 137 161720241409520723434880617120825312542736))
    (finish (stop 133 130 false 137 0))) (fork
    (finish (stop 270 266 true 141 1437234502485113711593728343385588038107216))
    (finish (stop 133 130 false 137 0)))) (fork (fork
    (finish (stop 262 259 true 137 102823413554773618418837177729975150706736))
    (finish (stop 133 130 false 137 0))) (fork
    (finish (stop 262 259 true 137 159443556550392228786557464494747892580464))
    (finish (stop 133 130 false 137 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 268 271 true 140 771272052510135666524818699367181527564296))
    (finish (stop 134 132 false 137 0)))
    (finish (stop 134 131 false 137 0))) (fork
    (finish (stop 263 259 true 137 134788201627153082081712168186117659557960))
    (finish (stop 134 131 false 137 0)))) (fork (fork
    (finish (stop 263 259 true 137 100446496159766972110194365570686572822568))
    (finish (stop 134 131 false 137 0))) (fork
    (finish (stop 263 259 true 137 166921876331427902044756339503826378686568))
    (finish (stop 134 131 false 137 0))))) (fork (fork (fork
    (finish (stop 269 266 true 140 745672908921524871012443962665956381032472))
    (finish (stop 134 131 false 137 0))) (fork
    (finish (stop 267 264 true 139 421275508748773827542751714932696813666392))
    (finish (stop 134 131 false 137 0)))) (fork (fork
    (finish (stop 267 264 true 139 370586419663522806074850754679802408468536))
    (finish (stop 134 131 false 137 0))) (fork
    (finish (stop 263 259 true 137 157891018251315447047005817848340450115704))
    (finish (stop 134 131 false 137 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 269 272 true 140 782836220185337248265198791242572679513092))
    (finish (stop 135 137 false 137 0)))
    (finish (stop 264 266 true 137 132))) (fork
    (finish (stop 264 265 true 137 148188222414714124023331774538558115676228))
    (finish (stop 135 135 false 137 0)))) (fork (fork
    (finish (stop 264 264 true 137 103745477146421421545789929314719715295268))
    (finish (stop 135 134 false 137 0))) (fork
    (finish (stop 266 265 true 138 206734752299975087690314684127957053603940))
    (finish (stop 135 134 false 137 0))))) (fork (fork (fork
    (finish (stop 268 267 true 139 383357140558663535549722934600321866924052))
    (finish (stop 135 133 false 137 0))) (fork
    (finish (stop 270 268 true 140 771043208852234664057936962234451775979604))
    (finish (stop 135 133 false 137 0)))) (fork (fork
    (finish (stop 270 268 true 140 773684482222780677201365979671772658663476))
    (finish (stop 135 133 false 137 0))) (fork
    (finish (stop 268 267 true 139 407317993204363340765659405095826549112948))
    (finish (stop 135 133 false 137 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 275 276 true 143 5658762347458349087005804125007765754347532))
    (finish (stop 135 133 false 137 0)))
    (finish (stop 135 132 false 137 0))) (fork
    (finish (stop 264 262 true 137 164844494873893006917501472322413970587724))
    (finish (stop 135 132 false 137 0)))) (fork (fork
    (finish (stop 264 262 true 137 136944196375591254973313835716918745497644))
    (finish (stop 135 132 false 137 0))) (fork
    (finish (stop 266 263 true 138 241038217071649289644757660890056844378220))
    (finish (stop 135 132 false 137 0))))) (fork (fork (fork
    (finish (stop 264 262 true 137 100614147013955430904407517023342344273948))
    (finish (stop 135 132 false 137 0))) (fork
    (finish (stop 266 263 true 138 205555285783328120661655593445142158114908))
    (finish (stop 135 132 false 137 0)))) (fork (fork
    (finish (stop 266 263 true 138 263872335984140878911313656391313676828732))
    (finish (stop 135 132 false 137 0))) (fork
    (finish (stop 268 267 true 139 435561429658801233233119497512663310663804))
    (finish (stop 135 132 false 137 0)))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 135 138 false 137 0)) (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 267 530 false 139 0)) (fork
    (finish (stop 271 535 false 140 0))
    (finish (stop 271 535 false 140 0))))
    (finish (stop 266 528 false 138 0)))
    (finish (stop 264 523 false 137 0)))
    (finish (stop 263 520 false 137 0)))
    (finish (stop 262 518 false 137 0)))
    (finish (stop 261 514 false 137 0)))
    (finish (stop 260 512 false 137 0)))
    (finish (stop 259 509 false 137 0)))
    (finish (stop 258 507 false 137 0)))
    (finish (stop 257 376 false 137 0)))
    (finish (stop 256 375 false 137 0)))
    (finish (stop 255 373 false 137 0)))
    (finish (stop 254 372 false 137 0)))
    (finish (stop 253 369 false 137 0)))
    (finish (stop 252 368 false 137 0)))
    (finish (stop 251 366 false 137 0)))
    (finish (stop 250 365 false 137 0)))
    (finish (stop 249 361 false 137 0)))
    (finish (stop 248 360 false 137 0)))
    (finish (stop 247 358 false 137 0)))
    (finish (stop 246 357 false 137 0)))
    (finish (stop 245 354 false 137 0)))
    (finish (stop 244 353 false 137 0)))
    (finish (stop 243 351 false 137 0)))
    (finish (stop 242 350 false 137 0)))
    (finish (stop 241 345 false 137 0)))
    (finish (stop 240 344 false 137 0)))
    (finish (stop 239 342 false 137 0)))
    (finish (stop 238 341 false 137 0)))
    (finish (stop 237 338 false 137 0)))
    (finish (stop 236 337 false 137 0)))
    (finish (stop 235 335 false 137 0)))
    (finish (stop 234 334 false 137 0)))
    (finish (stop 233 330 false 137 0)))
    (finish (stop 232 329 false 137 0)))
    (finish (stop 231 327 false 137 0)))
    (finish (stop 230 326 false 137 0)))
    (finish (stop 229 323 false 137 0)))
    (finish (stop 228 322 false 137 0)))
    (finish (stop 227 320 false 137 0)))
    (finish (stop 226 319 false 137 0)))
    (finish (stop 225 313 false 137 0)))
    (finish (stop 224 312 false 137 0)))
    (finish (stop 223 310 false 137 0)))
    (finish (stop 222 309 false 137 0)))
    (finish (stop 221 306 false 137 0)))
    (finish (stop 220 305 false 137 0)))
    (finish (stop 219 303 false 137 0)))
    (finish (stop 218 302 false 137 0)))
    (finish (stop 217 298 false 137 0)))
    (finish (stop 216 297 false 137 0)))
    (finish (stop 215 295 false 137 0)))
    (finish (stop 214 294 false 137 0)))
    (finish (stop 213 291 false 137 0)))
    (finish (stop 212 290 false 137 0)))
    (finish (stop 211 288 false 137 0)))
    (finish (stop 210 287 false 137 0)))
    (finish (stop 209 282 false 137 0)))
    (finish (stop 208 281 false 137 0)))
    (finish (stop 207 279 false 137 0)))
    (finish (stop 206 278 false 137 0)))
    (finish (stop 205 275 false 137 0)))
    (finish (stop 204 274 false 137 0)))
    (finish (stop 203 272 false 137 0)))
    (finish (stop 202 271 false 137 0)))
    (finish (stop 201 267 false 137 0)))
    (finish (stop 200 266 false 137 0)))
    (finish (stop 199 264 false 137 0)))
    (finish (stop 198 263 false 137 0)))
    (finish (stop 197 260 false 137 0)))
    (finish (stop 196 259 false 137 0)))
    (finish (stop 195 257 false 137 0)))
    (finish (stop 194 256 false 137 0)))
    (finish (stop 193 249 false 137 0)))
    (finish (stop 192 248 false 137 0)))
    (finish (stop 191 246 false 137 0)))
    (finish (stop 190 245 false 137 0)))
    (finish (stop 189 242 false 137 0)))
    (finish (stop 188 241 false 137 0)))
    (finish (stop 187 239 false 137 0)))
    (finish (stop 186 238 false 137 0)))
    (finish (stop 185 234 false 137 0)))
    (finish (stop 184 233 false 137 0)))
    (finish (stop 183 231 false 137 0)))
    (finish (stop 182 230 false 137 0)))
    (finish (stop 181 227 false 137 0)))
    (finish (stop 180 226 false 137 0)))
    (finish (stop 179 224 false 137 0)))
    (finish (stop 178 223 false 137 0)))
    (finish (stop 177 218 false 137 0)))
    (finish (stop 176 217 false 137 0)))
    (finish (stop 175 215 false 137 0)))
    (finish (stop 174 214 false 137 0)))
    (finish (stop 173 211 false 137 0)))
    (finish (stop 172 210 false 137 0)))
    (finish (stop 171 208 false 137 0)))
    (finish (stop 170 207 false 137 0)))
    (finish (stop 169 203 false 137 0)))
    (finish (stop 168 202 false 137 0)))
    (finish (stop 167 200 false 137 0)))
    (finish (stop 166 199 false 137 0)))
    (finish (stop 165 196 false 137 0)))
    (finish (stop 164 195 false 137 0)))
    (finish (stop 163 193 false 137 0)))
    (finish (stop 162 192 false 137 0)))
    (finish (stop 161 186 false 137 0)))
    (finish (stop 160 185 false 137 0)))
    (finish (stop 159 183 false 137 0)))
    (finish (stop 158 182 false 137 0)))
    (finish (stop 157 179 false 137 0)))
    (finish (stop 156 178 false 137 0)))
    (finish (stop 155 176 false 137 0)))
    (finish (stop 154 175 false 137 0)))
    (finish (stop 153 171 false 137 0)))
    (finish (stop 152 170 false 137 0)))
    (finish (stop 151 168 false 137 0)))
    (finish (stop 150 167 false 137 0)))
    (finish (stop 149 164 false 137 0)))
    (finish (stop 148 163 false 137 0)))
    (finish (stop 147 161 false 137 0)))
    (finish (stop 146 160 false 137 0)))
    (finish (stop 145 155 false 137 0)))
    (finish (stop 144 154 false 137 0)))
    (finish (stop 143 152 false 137 0)))
    (finish (stop 142 151 false 137 0)))
    (finish (stop 141 148 false 137 0)))
    (finish (stop 140 147 false 137 0)))
    (finish (stop 139 145 false 137 0)))
    (finish (stop 138 144 false 137 0)))
    (finish (stop 137 140 false 137 0))))
    (finish (stop 265 266 true 137 130))) (fork
    (finish (stop 269 269 true 139 368860124136666019858212555146636619153474))
    (finish (stop 136 137 false 137 0)))) (fork (fork
    (finish (stop 267 267 true 138 208088773615580672992981496552210944753698))
    (finish (stop 136 136 false 137 0))) (fork
    (finish (stop 265 264 true 137 149093534443880913045554135013491730284642))
    (finish (stop 136 136 false 137 0))))) (fork (fork (fork
    (finish (stop 267 266 true 138 211062713352369551556327717873050380664850))
    (finish (stop 136 135 false 137 0))) (fork
    (finish (stop 269 267 true 139 403888752794648497074859356351236052877394))
    (finish (stop 136 135 false 137 0)))) (fork (fork
    (finish (stop 265 263 true 137 141452396163263729556592745621908287914034))
    (finish (stop 136 135 false 137 0))) (fork
    (finish (stop 267 266 true 138 184858395829799820276478255487308080873586))
    (finish (stop 136 135 false 137 0)))))) (fork (fork (fork (fork
    (finish (stop 265 262 true 137 141365355210352204191550454173241897975818))
    (finish (stop 136 134 false 137 0))) (fork
    (finish (stop 269 269 true 139 441379833484633869722351994491531742412874))
    (finish (stop 136 134 false 137 0)))) (fork (fork
    (finish (stop 265 262 true 137 136412026055468209990466023747621708890154))
    (finish (stop 136 134 false 137 0))) (fork
    (finish (stop 267 267 true 138 228444114118586157977962314945665649606762))
    (finish (stop 136 134 false 137 0))))) (fork (fork (fork
    (finish (stop 265 262 true 137 137330617470350662643895466294951077216282))
    (finish (stop 136 134 false 137 0))) (fork
    (finish (stop 267 266 true 138 267921718626411252129884296492438712746074))
    (finish (stop 136 134 false 137 0)))) (fork (fork
    (finish (stop 265 262 true 137 109822995708099774218895496719567924756538))
    (finish (stop 136 134 false 137 0))) (fork
    (finish (stop 265 262 true 137 108890357414700308308279874378165827666042))
    (finish (stop 136 134 false 137 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 266 270 true 138 211456781910872789989299836805361053011974))
    (finish (stop 136 139 false 137 0)))
    (finish (stop 265 266 true 137 134))) (fork
    (finish (stop 267 267 true 138 260876180915710408646342536670525211541574))
    (finish (stop 136 137 false 137 0)))) (fork (fork
    (finish (stop 265 264 true 137 112509390581064300285527766923102742642726))
    (finish (stop 136 136 false 137 0))) (fork
    (finish (stop 265 264 true 137 152542225565464379713751412359757660422246))
    (finish (stop 136 136 false 137 0))))) (fork (fork (fork
    (finish (stop 265 263 true 137 142359682949430720683569447211376131964950))
    (finish (stop 136 135 false 137 0))) (fork
    (finish (stop 265 263 true 137 127159243059010898907126329211018299834454))
    (finish (stop 136 135 false 137 0)))) (fork (fork
    (finish (stop 265 263 true 137 168514656166503842978456776030000261365814))
    (finish (stop 136 135 false 137 0))) (fork
    (finish (stop 265 263 true 137 126585040494589108408375353964617774661750))
    (finish (stop 136 135 false 137 0)))))) (fork (fork (fork (fork
    (finish (stop 265 262 true 137 117150444353191710527432527215069796237326))
    (finish (stop 136 134 false 137 0))) (fork
    (finish (stop 267 264 true 138 193656242123952473264516034574998042574926))
    (finish (stop 136 134 false 137 0)))) (fork (fork
    (finish (stop 265 262 true 137 115948034173084960866456504517686196174894))
    (finish (stop 136 134 false 137 0))) (fork
    (finish (stop 267 264 true 138 258832592251221958435320926006029817217134))
    (finish (stop 136 134 false 137 0))))) (fork (fork (fork
    (finish (stop 267 264 true 138 204809249721217829463198006528709461278750))
    (finish (stop 136 134 false 137 0))) (fork
    (finish (stop 267 264 true 138 229136168350690673088544140103648683229278))
    (finish (stop 136 134 false 137 0)))) (fork (fork
    (finish (stop 267 264 true 138 176255622507069070371714927659747920314430))
    (finish (stop 136 134 false 137 0))) (fork
    (finish (stop 265 262 true 137 126))
    (finish (stop 136 134 false 137 0))))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 136 138 false 137 0)) (fork (fork (fork (fork (fork (fork
    (finish (stop 266 281 true 137 108890357414700308308279874378165827666049))
    (finish (stop 269 284 true 138 194194876530709088218951813106920710987905)))
    (finish (stop 142 154 false 137 0)))
    (finish (stop 141 152 false 137 0)))
    (finish (stop 140 148 false 137 0)))
    (finish (stop 139 146 false 137 0)))
    (finish (stop 138 143 false 137 0)))) (fork
    (finish (stop 266 268 true 137 172052910432440419812074534987990663430209))
    (finish (stop 137 140 false 137 0)))) (fork (fork
    (finish (stop 266 267 true 137 132521593932985460912756810245699016851489))
    (finish (stop 137 139 false 137 0))) (fork
    (finish (stop 266 267 true 137 112645414171087656629017511563529019195489))
    (finish (stop 137 139 false 137 0))))) (fork (fork (fork
    (finish (stop 266 266 true 137 134198768357981079038828547006932080132113))
    (finish (stop 137 138 false 137 0))) (fork
    (finish (stop 270 269 true 139 394626942139985026325435866224874932404305))
    (finish (stop 137 138 false 137 0)))) (fork (fork
    (finish (stop 266 266 true 137 172663234417830557692861610328195063611441))
    (finish (stop 137 138 false 137 0))) (fork
    (finish (stop 266 266 true 137 99575127620239617870969994499721172877425))
    (finish (stop 137 138 false 137 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 265 271 true 137 129184162979488904845295358114512034889737))
    (finish (stop 137 142 false 137 0)))
    (finish (stop 266 269 true 137 137))) (fork
    (finish (stop 266 268 true 137 154232322440641586665518453768820499677257))
    (finish (stop 137 140 false 137 0)))) (fork (fork
    (finish (stop 266 267 true 137 157370278581650292434622900404622995750953))
    (finish (stop 137 139 false 137 0))) (fork
    (finish (stop 268 268 true 138 258796869248835238821236636191284782956649))
    (finish (stop 137 139 false 137 0))))) (fork (fork (fork
    (finish (stop 268 267 true 138 270243216937001356834975742371901512613913))
    (finish (stop 137 138 false 137 0))) (fork
    (finish (stop 266 266 true 137 136529506539337714128156180397549177274457))
    (finish (stop 137 138 false 137 0)))) (fork (fork
    (finish (stop 272 270 true 140 705180961061899538124076781962156245516345))
    (finish (stop 137 138 false 137 0))) (fork
    (finish (stop 268 267 true 138 228669750570870647447387736194148238098553))
    (finish (stop 137 138 false 137 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 271 275 true 140 722263666544353668873446424873472293701637))
    (finish (stop 137 141 false 137 0)))
    (finish (stop 266 268 true 137 133))) (fork
    (finish (stop 266 267 true 137 138849104923917777156447046676045069549637))
    (finish (stop 137 139 false 137 0)))) (fork (fork
    (finish (stop 268 267 true 138 199989192925971125670250673354583352279077))
    (finish (stop 137 138 false 137 0))) (fork
    (finish (stop 268 267 true 138 234898191036713534068502007187849521135717))
    (finish (stop 137 138 false 137 0))))) (fork (fork (fork
    (finish (stop 266 265 true 137 114491929322208386633997314247887937339413))
    (finish (stop 137 137 false 137 0))) (fork
    (finish (stop 268 266 true 138 264034112978409475115714359495682911371349))
    (finish (stop 137 137 false 137 0)))) (fork (fork
    (finish (stop 266 265 true 137 108682531905554255840719091728057616039989))
    (finish (stop 137 137 false 137 0))) (fork
    (finish (stop 270 269 true 139 433519735457275602452339249868072701395061))
    (finish (stop 137 137 false 137 0)))))) (fork (fork (fork (fork
    (finish (stop 266 264 true 137 108207274688297935944936570658684190326797))
    (finish (stop 137 136 false 137 0))) (fork
    (finish (stop 270 271 true 139 378146764314303950551386840285298429001805))
    (finish (stop 137 136 false 137 0)))) (fork (fork
    (finish (stop 266 264 true 137 141266735209283209525604954190199627186221))
    (finish (stop 137 136 false 137 0))) (fork
    (finish (stop 270 270 true 139 400536271969868699982104181474276231086189))
    (finish (stop 137 136 false 137 0))))) (fork (fork (fork
    (finish (stop 266 264 true 137 123976962047609516554965659614119771242525))
    (finish (stop 137 136 false 137 0))) (fork
    (finish (stop 268 265 true 138 241555824935466045212740270852871521566813))
    (finish (stop 137 136 false 137 0)))) (fork (fork
    (finish (stop 266 264 true 137 171150436627386417088022895557715251167293))
    (finish (stop 137 136 false 137 0))) (fork
    (finish (stop 266 264 true 137 125))
    (finish (stop 137 136 false 137 0)))))))) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 265 269 true 137 136408776192161429347022615888552750301699))
    (finish (stop 137 140 false 137 0)))
    (finish (stop 266 267 true 137 131))) (fork
    (finish (stop 274 273 true 141 1446249623371666947391069289076441636405315))
    (finish (stop 137 138 false 137 0)))) (fork (fork
    (finish (stop 266 265 true 137 171502599212303390690624669905398303555619))
    (finish (stop 137 137 false 137 0))) (fork
    (finish (stop 272 271 true 140 738717962793117006290252249088402057592931))
    (finish (stop 137 137 false 137 0))))) (fork (fork (fork
    (finish (stop 266 264 true 137 167639404545494613224554678803065550667795))
    (finish (stop 137 136 false 137 0))) (fork
    (finish (stop 266 264 true 137 155604389506985826538166738436566022094931))
    (finish (stop 137 136 false 137 0)))) (fork (fork
    (finish (stop 268 267 true 138 205562477988996452215956173876859181727795))
    (finish (stop 137 136 false 137 0))) (fork
    (finish (stop 268 267 true 138 230881585955856747459899671142454731473011))
    (finish (stop 137 136 false 137 0)))))) (fork (fork (fork (fork
    (finish (stop 266 263 true 137 149848219707145683345147823663748262002699))
    (finish (stop 137 135 false 137 0))) (fork
    (finish (stop 266 263 true 137 142123148332738086143805231459152171106379))
    (finish (stop 137 135 false 137 0)))) (fork (fork
    (finish (stop 266 263 true 137 133971314330877666369881650407586125578283))
    (finish (stop 137 135 false 137 0))) (fork
    (finish (stop 274 272 true 141 1421716344345628211798390407438181091770475))
    (finish (stop 137 135 false 137 0))))) (fork (fork (fork
    (finish (stop 266 263 true 137 135984273142678009753853923498468443160603))
    (finish (stop 137 135 false 137 0))) (fork
    (finish (stop 268 267 true 138 202621048053101777626269065605566519312475))
    (finish (stop 137 135 false 137 0)))) (fork (fork
    (finish (stop 268 267 true 138 191697735284550746260378895407970619752507))
    (finish (stop 137 135 false 137 0))) (fork
    (finish (stop 268 267 true 138 217780714829400616616559748756331655331963))
    (finish (stop 137 135 false 137 0))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 285 287 true 147 89270417059729269290942954442151382999244807))
    (finish (stop 137 140 false 137 0)))
    (finish (stop 266 267 true 137 135))) (fork
    (finish (stop 266 266 true 137 155477484332422588677386047982277838766151))
    (finish (stop 137 138 false 137 0)))) (fork (fork
    (finish (stop 270 268 true 139 425495821652540696241111973578169045221415))
    (finish (stop 137 137 false 137 0))) (fork
    (finish (stop 266 265 true 137 152017201276316772083264922692932241195111))
    (finish (stop 137 137 false 137 0))))) (fork (fork (fork
    (finish (stop 266 264 true 137 160139796054341194560512926385569045413911))
    (finish (stop 137 136 false 137 0))) (fork
    (finish (stop 268 266 true 138 197243572994540579782714061607835852079191))
    (finish (stop 137 136 false 137 0)))) (fork (fork
    (finish (stop 270 267 true 139 385001894426613241534612551189503401787447))
    (finish (stop 137 136 false 137 0))) (fork
    (finish (stop 266 264 true 137 166057795057417970170126808426702887190647))
    (finish (stop 137 136 false 137 0)))))) (fork (fork (fork (fork
    (finish (stop 266 263 true 137 127063418340140795535719087930913801109519))
    (finish (stop 137 135 false 137 0))) (fork
    (finish (stop 266 263 true 137 169170397654894581025119626695344207691855))
    (finish (stop 137 135 false 137 0)))) (fork (fork
    (finish (stop 276 274 true 142 2861442939076848666453331811058348300697647))
    (finish (stop 137 135 false 137 0))) (fork
    (finish (stop 266 263 true 137 101499849758136176054934707123007111823471))
    (finish (stop 137 135 false 137 0))))) (fork (fork (fork
    (finish (stop 272 270 true 140 698062544442916350785755812269330014404639))
    (finish (stop 137 135 false 137 0))) (fork
    (finish (stop 268 265 true 138 257971068670192685450938536373082497482847))
    (finish (stop 137 135 false 137 0)))) (fork (fork
    (finish (stop 266 263 true 137 124863068416308685423687009298088854552639))
    (finish (stop 137 135 false 137 0))) (fork
    (finish (stop 266 263 true 137 127))
    (finish (stop 137 135 false 137 0)))))))))).

Theorem result : confirms 97097438265354544109475906553460355493952 2 data=true.
Proof. vm_compute;reflexivity. Qed.
