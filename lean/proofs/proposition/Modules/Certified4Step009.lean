import Certified4Step008
import XausaChunks

open Hex.ECPP

private def candidate : Nat := 793803575432158786974899018081693139757914298302893173323959628378089
private def curveA : Nat := 567006575344777625480361339779342093897052276374779457918833564665675
private def curveB : Nat := 0
private def baseX : Nat := 78681443564489048158749722999836118352835727908903995873122109693579
private def baseY : Nat := 402549647319440181053325784975636452283736834667702082969774144823884
private def basePoint : Point := .affine baseX baseY
private def checkpoint0 : Point := .infinity

private def checkpoint1 : Point :=
  .affine 147602938616515542432323148308267173735386277904649942464807447385394 720767379771454814830218733968025573768978648044446228149076459233259

private theorem step1 :
  runChunk candidate curveA curveB basePoint checkpoint0 (32, 1943747) = some checkpoint1 :=
  by decide +kernel

private def checkpoint2 : Point :=
  .affine 304751298749354656885833749934439203950559493856905625092267583044242 243909722514275063010807812389306046631839126062263790459211596702014

private theorem step2 :
  runChunk candidate curveA curveB basePoint checkpoint1 (32, 1695601012) = some checkpoint2 :=
  by decide +kernel

private def checkpoint3 : Point :=
  .affine 477806522987775185311746834082984313141498166717465961336962501672096 371316861664668029185558289373162961026928651793751817638411986958553

private theorem step3 :
  runChunk candidate curveA curveB basePoint checkpoint2 (32, 3011168811) = some checkpoint3 :=
  by decide +kernel

private def checkpoint4 : Point :=
  .affine 514397117023938638654590029573129186220914262005408476729844484037298 791598798582854271762821332070064082480654022953741500834517630315898

private theorem step4 :
  runChunk candidate curveA curveB basePoint checkpoint3 (32, 112902835) = some checkpoint4 :=
  by decide +kernel

private def checkpoint5 : Point :=
  .affine 62873053819039253383772879061182126695913939081971877083660500762539 211482036190462631991419691613015868309233964398677450655687289659115

private theorem step5 :
  runChunk candidate curveA curveB basePoint checkpoint4 (32, 2193606693) = some checkpoint5 :=
  by decide +kernel

private def checkpoint6 : Point :=
  .affine 307982023545495835047040221381237958739307740736014250454177022031880 582420676701719859979820670785048470389292157126730000627980504089086

private theorem step6 :
  runChunk candidate curveA curveB basePoint checkpoint5 (32, 2663817343) = some checkpoint6 :=
  by decide +kernel

private def checkpoint7 : Point :=
  .infinity

private theorem step7 :
  runChunk candidate curveA curveB basePoint checkpoint6 (32, 2125372233) = some checkpoint7 :=
  by decide +kernel

private def trail : List TrailChunk :=
  [(32, 1943747, checkpoint1),
    (32, 1695601012, checkpoint2),
    (32, 3011168811, checkpoint3),
    (32, 112902835, checkpoint4),
    (32, 2193606693, checkpoint5),
    (32, 2663817343, checkpoint6),
    (32, 2125372233, checkpoint7)]

private theorem validTrail : TrailValid candidate curveA curveB basePoint checkpoint0 trail :=
  ⟨step1, step2, step3, step4, step5, step6, step7, rfl⟩

theorem XausaPrime.p793803575432158786974899018081693139757914298302893173323959628378089 : Nat.Prime 793803575432158786974899018081693139757914298302893173323959628378089 :=
  prime_of_verified_trail (a := curveA) (b := curveB) (x := baseX) (y := baseY)
    (u := 340202537694234103113815089465258808413741643669418157810698298260941) (trail := trail)
    XausaPrime.p12201100144976310897247141378445944687422633732331550109485407049 (by decide +kernel) (by decide +kernel) validTrail
