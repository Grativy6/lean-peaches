(* The input tree is proposed. The bounds and all equations are checked. *)
From Stdlib Require Import ZArith.
Require Import MixedTail BranchModel AllDigits.
Open Scope Z_scope.

Definition data : plan :=
  bundle 93 93 86 (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 73 70 false 80 0))
    (finish (stop 149 145 true 81 1888946593147858085478464))) (fork
    (finish (stop 150 146 true 81 1503938420385242603847712))
    (finish (stop 75 71 false 80 0)))) (fork (fork (fork
    (finish (stop 150 150 true 81 1262414960870603225038864))
    (finish (stop 76 74 false 80 0)))
    (finish (stop 76 73 false 80 0))) (fork
    (finish (stop 153 150 true 82 2832075587751015172014128))
    (finish (stop 76 73 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 155 155 true 83 5124720106190922768601096))
    (finish (stop 77 77 false 80 0)))
    (finish (stop 150 148 true 80 72))) (fork
    (finish (stop 154 152 true 82 2503845922946951598309416))
    (finish (stop 77 75 false 80 0)))) (fork (fork
    (finish (stop 150 146 true 80 1200840156846084547674136))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 154 152 true 82 2990733723182382184398904))
    (finish (stop 77 74 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 77 77 false 80 0)) (fork
    (finish (stop 155 155 true 82 2455630571092215511121988))
    (finish (stop 152 154 true 80 892374830651207173927876)))) (fork
    (finish (stop 151 149 true 80 1035542330099128407687204))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 154 155 true 82 3275350709490112540966932))
    (finish (stop 78 77 false 80 0)))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 155 152 true 82 2955139919844226677866548))
    (finish (stop 78 76 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 152 153 true 81 1595707063555629530054668))
    (finish (stop 78 79 false 80 0)))
    (finish (stop 151 149 true 80 76))) (fork
    (finish (stop 155 151 true 82 2785112942971734324150316))
    (finish (stop 78 77 false 80 0)))) (fork (fork
    (finish (stop 153 149 true 81 1379693947606857875980316))
    (finish (stop 78 76 false 80 0))) (fork
    (finish (stop 153 149 true 81 1626855253348592776118332))
    (finish (stop 78 76 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 76 75 false 80 0))
    (finish (stop 156 154 true 83 5213492597088088315920450))) (fork
    (finish (stop 161 157 true 85 19806115944149595109457954))
    (finish (stop 78 77 false 80 0)))) (fork (fork (fork
    (finish (stop 156 159 true 82 2750140308289454205304850))
    (finish (stop 80 80 false 80 0)))
    (finish (stop 80 79 false 80 0))) (fork (fork (fork (fork
    (finish (stop 156 163 true 81 1973666281451482144309298))
    (finish (stop 157 163 true 81 1758840627251491327562290)))
    (finish (stop 83 89 false 80 0)))
    (finish (stop 82 87 false 80 0)))
    (finish (stop 81 80 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 151 152 true 80 1127643881478466358386698))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 74))) (fork
    (finish (stop 154 154 true 81 1583262242941041505206314))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 152 149 true 80 1141198181241800370421786))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 152 149 true 80 894298152693439062343738))
    (finish (stop 79 77 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 153 154 true 81 1868338940073851762787334))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 152 true 80 70))) (fork
    (finish (stop 156 154 true 82 2440535138587510556327974))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 151 153 true 80 1186280540860806986727446))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 156 154 true 82 2502928022897206801465398))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 153 true 81 1210834454183650034712590))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 151 true 80 78))) (fork
    (finish (stop 156 153 true 82 3096853424933098691231790))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 163 163 true 86 39297849525712892154871838))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 151 true 81 1303373149272022078980158))
    (finish (stop 79 77 false 80 0)))))))) (fork (fork (fork (fork (fork (fork
    (finish (stop 74 71 false 80 0))
    (finish (stop 150 146 true 81 1888946593147858085478465))) (fork
    (finish (stop 149 146 true 80 939963748209458205949985))
    (finish (stop 76 72 false 80 0)))) (fork (fork (fork
    (finish (stop 157 157 true 84 9878096536147865027739665))
    (finish (stop 77 75 false 80 0)))
    (finish (stop 77 74 false 80 0))) (fork
    (finish (stop 152 148 true 81 1258430508114992881991729))
    (finish (stop 77 74 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 156 156 true 83 4963913374197098001567753))
    (finish (stop 78 78 false 80 0)))
    (finish (stop 151 149 true 80 73))) (fork
    (finish (stop 153 152 true 81 1217131671802059857854505))
    (finish (stop 78 76 false 80 0)))) (fork (fork (fork
    (finish (stop 154 155 true 82 2562636924381936574529561))
    (finish (stop 78 76 false 80 0)))
    (finish (stop 78 75 false 80 0))) (fork
    (finish (stop 155 153 true 82 2729822975003834286342201))
    (finish (stop 78 75 false 80 0)))))) (fork (fork (fork (fork
    (finish (stop 78 78 false 80 0)) (fork (fork (fork (fork (fork (fork
    (finish (stop 154 165 true 81 1571367447174874444857413))
    (finish (stop 155 166 true 81 1387888990876270343041093)))
    (finish (stop 84 92 false 80 0)))
    (finish (stop 83 90 false 80 0)))
    (finish (stop 82 87 false 80 0)))
    (finish (stop 81 85 false 80 0)))
    (finish (stop 80 81 false 80 0)))) (fork
    (finish (stop 156 153 true 82 2515297101382568520974373))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 151 153 true 80 1174953521299499775950869))
    (finish (stop 79 78 false 80 0)))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 152 true 81 1869945239787237112021045))
    (finish (stop 79 77 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 153 154 true 81 1991345181476015096758285))
    (finish (stop 79 80 false 80 0)))
    (finish (stop 152 150 true 80 77))) (fork
    (finish (stop 154 151 true 81 2041069265944409200918573))
    (finish (stop 79 78 false 80 0)))) (fork (fork
    (finish (stop 154 150 true 81 1278522809786045923590173))
    (finish (stop 79 77 false 80 0))) (fork
    (finish (stop 154 150 true 81 1310456698996326546800701))
    (finish (stop 79 77 false 80 0))))))) (fork (fork (fork (fork (fork
    (finish (stop 77 76 false 80 0))
    (finish (stop 157 155 true 83 4911261142184431022243907))) (fork
    (finish (stop 154 151 true 81 1212070219877819497840675))
    (finish (stop 79 78 false 80 0)))) (fork (fork (fork
    (finish (stop 154 155 true 81 1958022847800884079886355))
    (finish (stop 80 79 false 80 0)))
    (finish (stop 80 78 false 80 0))) (fork
    (finish (stop 155 155 true 81 1232599779185836976767027))
    (finish (stop 80 78 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 157 162 true 81 1406563720077889284693003))
    (finish (stop 83 88 false 80 0)))
    (finish (stop 156 159 true 80 75))) (fork
    (finish (stop 159 162 true 81 1246663529715736688721963)) (fork (fork (fork (fork (fork (fork (fork
    (finish (stop 91 102 false 80 0))
    (finish (stop 160 176 true 81 1724693336747585671520363)))
    (finish (stop 90 97 false 80 0)))
    (finish (stop 89 96 false 80 0)))
    (finish (stop 88 94 false 80 0)))
    (finish (stop 87 93 false 80 0)))
    (finish (stop 86 90 false 80 0)))
    (finish (stop 85 89 false 80 0))))) (fork (fork (fork
    (finish (stop 154 153 true 80 1107748828345003312939035))
    (finish (stop 82 82 false 80 0)))
    (finish (stop 82 81 false 80 0))) (fork
    (finish (stop 161 161 true 83 5279458153895673672499259))
    (finish (stop 82 81 false 80 0)))))) (fork (fork (fork (fork (fork
    (finish (stop 158 160 true 82 2562393860202125747726599))
    (finish (stop 82 84 false 80 0)))
    (finish (stop 155 157 true 80 906694364710971881029703))) (fork
    (finish (stop 157 157 true 81 1709832417901489502027815))
    (finish (stop 82 82 false 80 0)))) (fork (fork (fork
    (finish (stop 154 157 true 80 1081904291352242844336151))
    (finish (stop 82 82 false 80 0)))
    (finish (stop 82 81 false 80 0))) (fork
    (finish (stop 157 157 true 81 1724678337171474528337975))
    (finish (stop 82 81 false 80 0))))) (fork (fork (fork (fork
    (finish (stop 161 165 true 83 5264743096770263638245391))
    (finish (stop 83 87 false 80 0)))
    (finish (stop 156 157 true 80 79))) (fork
    (finish (stop 158 157 true 81 2006929202329445730353199))
    (finish (stop 83 85 false 80 0)))) (fork (fork (fork
    (finish (stop 160 165 true 82 3272097927095769102286879))
    (finish (stop 84 86 false 80 0)))
    (finish (stop 84 85 false 80 0))) (fork
    (finish (stop 162 164 true 82 2975681180018235190280255)) (fork
    (finish (stop 86 88 false 80 0))
    (finish (stop 159 165 true 80 1208925819614629174706175)))))))))).

Theorem result : confirms 862346668373792835760181 0 data=true.
Proof. vm_compute;reflexivity. Qed.
