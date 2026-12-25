import Certified5Step004
import XausaChunks

open Hex.ECPP

private def candidate : Nat := 20500331768972145932752375618466807575195988844867313973432959
private def curveA : Nat := 20500331768972145932752375618466807575195988844867310582338175
private def curveB : Nat := 20500331768972145932752375618466807575195988844789327836320383
private def baseX : Nat := 3640207746596007357940405524119710511168250164394589055083450
private def baseY : Nat := 13020159474152394227757825957764907275829958854369208711242791
private def basePoint : Point := .affine baseX baseY
private def checkpoint0 : Point := .infinity

private def checkpoint1 : Point :=
  .affine 13757648036954519242494495443638014984724444160127222458959135 10743576226721854013150317687374337121691621422828978339662025

private theorem step1 :
  runChunk candidate curveA curveB basePoint checkpoint0 (32, 340985139) = some checkpoint1 :=
  by decide +kernel

private def checkpoint2 : Point :=
  .affine 8020831535786771441337151765602173685714009336704154838909186 13609340125415593513488479898281222409991088151715206063150231

private theorem step2 :
  runChunk candidate curveA curveB basePoint checkpoint1 (32, 1247899068) = some checkpoint2 :=
  by decide +kernel

private def checkpoint3 : Point :=
  .affine 18376471201022703999101141030629712096251224104776881164852066 3802497015169475037102737881413122011075774690863643695986088

private theorem step3 :
  runChunk candidate curveA curveB basePoint checkpoint2 (32, 3612143370) = some checkpoint3 :=
  by decide +kernel

private def checkpoint4 : Point :=
  .affine 6889222770042361670377104498162846831774299710000563022309334 6011126579487145330459363983651322587815106163429413440968451

private theorem step4 :
  runChunk candidate curveA curveB basePoint checkpoint3 (32, 2363381300) = some checkpoint4 :=
  by decide +kernel

private def checkpoint5 : Point :=
  .infinity

private theorem step5 :
  runChunk candidate curveA curveB basePoint checkpoint4 (32, 1736482505) = some checkpoint5 :=
  by decide +kernel

private def trail : List TrailChunk :=
  [(32, 340985139, checkpoint1),
    (32, 1247899068, checkpoint2),
    (32, 3612143370, checkpoint3),
    (32, 2363381300, checkpoint4),
    (32, 1736482505, checkpoint5)]

private theorem validTrail : TrailValid candidate curveA curveB basePoint checkpoint0 trail :=
  ⟨step1, step2, step3, step4, step5, rfl⟩

theorem XausaPrime.p20500331768972145932752375618466807575195988844867313973432959 : Nat.Prime 20500331768972145932752375618466807575195988844867313973432959 :=
  prime_of_verified_trail (a := curveA) (b := curveB) (x := baseX) (y := baseY)
    (u := 15134802034411213637236355956408478165882230633228048764597185) (trail := trail)
    XausaPrime.p116031230282653954202040499826900168609059872457 (by decide +kernel) (by decide +kernel) validTrail
