import Certified5Step005
import XausaChunks

open Hex.ECPP

private def candidate : Nat := 27372025232598426045893786784127517613559490943476250821323089016136609917
private def curveA : Nat := 0
private def curveB : Nat := 19463022698603085206734807133314674358503523770035123623753690081109884787
private def baseX : Nat := 13283075494535736994325975461427333765417941877443366353595722247995284040
private def baseY : Nat := 17672229351353776011426101007605404985051381000068548185575226810333625316
private def basePoint : Point := .affine baseX baseY
private def checkpoint0 : Point := .infinity

private def checkpoint1 : Point :=
  .affine 20646132143112503095001205551052778111733361825995336794577556079782270643 21427431165796373031773079809163836916776434296815737517814864802156073589

private theorem step1 :
  runChunk candidate curveA curveB basePoint checkpoint0 (32, 3265) = some checkpoint1 :=
  by decide +kernel

private def checkpoint2 : Point :=
  .affine 17916949232782584532597313322187422221825228918336221677467460367948226008 5872535603131549272587848639941322882153402665209591490299424578175560537

private theorem step2 :
  runChunk candidate curveA curveB basePoint checkpoint1 (32, 3827982666) = some checkpoint2 :=
  by decide +kernel

private def checkpoint3 : Point :=
  .affine 1373684945608482736054299371539132280964992851339717027878731635823100870 11324233034247087681126373055648352280319879859033578384522609749170500165

private theorem step3 :
  runChunk candidate curveA curveB basePoint checkpoint2 (32, 1763018039) = some checkpoint3 :=
  by decide +kernel

private def checkpoint4 : Point :=
  .affine 12094679321002659519400401933496051865668415944677864457628350077731784251 25592633391356507089285350761476169028371453860782929688661581192392650754

private theorem step4 :
  runChunk candidate curveA curveB basePoint checkpoint3 (32, 3476022795) = some checkpoint4 :=
  by decide +kernel

private def checkpoint5 : Point :=
  .affine 14300781158982739102024213431126775352767245969713174632339720820427856403 1196505538117916510895520493000769194844796001900242852780897789541336765

private theorem step5 :
  runChunk candidate curveA curveB basePoint checkpoint4 (32, 610748851) = some checkpoint5 :=
  by decide +kernel

private def checkpoint6 : Point :=
  .affine 17813896826055126366751449598053039324149690492273654838764822842935252875 5305253829343003643596869120456167145956173040797931360875995122359293831

private theorem step6 :
  runChunk candidate curveA curveB basePoint checkpoint5 (32, 2346334755) = some checkpoint6 :=
  by decide +kernel

private def checkpoint7 : Point :=
  .infinity

private theorem step7 :
  runChunk candidate curveA curveB basePoint checkpoint6 (32, 2492043903) = some checkpoint7 :=
  by decide +kernel

private def trail : List TrailChunk :=
  [(32, 3265, checkpoint1),
    (32, 3827982666, checkpoint2),
    (32, 1763018039, checkpoint3),
    (32, 3476022795, checkpoint4),
    (32, 610748851, checkpoint5),
    (32, 2346334755, checkpoint6),
    (32, 2492043903, checkpoint7)]

private theorem validTrail : TrailValid candidate curveA curveB basePoint checkpoint0 trail :=
  ⟨step1, step2, step3, step4, step5, step6, step7, rfl⟩

theorem XausaPrime.p27372025232598426045893786784127517613559490943476250821323089016136609917 : Nat.Prime 27372025232598426045893786784127517613559490943476250821323089016136609917 :=
  prime_of_verified_trail (a := curveA) (b := curveB) (x := baseX) (y := baseY)
    (u := 7096450986229221567453944721810837899811719874234583546268949004183565534) (trail := trail)
    XausaPrime.p20500331768972145932752375618466807575195988844867313973432959 (by decide +kernel) (by decide +kernel) validTrail
