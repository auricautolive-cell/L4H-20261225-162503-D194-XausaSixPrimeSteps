import Certified4Step003
import XausaChunks

open Hex.ECPP

private def candidate : Nat := 8730277701873725920082722920153973788613
private def curveA : Nat := 0
private def curveB : Nat := 3547526055460462820878889807683418785440
private def baseX : Nat := 2784900700554228835845429156209495292266
private def baseY : Nat := 2214468457594396155627825750208572169273
private def basePoint : Point := .affine baseX baseY
private def checkpoint0 : Point := .infinity

private def checkpoint1 : Point :=
  .affine 4924985580303620110892271124353771068825 4448358934649241988189348492897414453682

private theorem step1 :
  runChunk candidate curveA curveB basePoint checkpoint0 (32, 18826515) = some checkpoint1 :=
  by decide +kernel

private def checkpoint2 : Point :=
  .affine 7070420763219418997606523515565036790858 5649190868288409576577328910911900289120

private theorem step2 :
  runChunk candidate curveA curveB basePoint checkpoint1 (32, 2962151366) = some checkpoint2 :=
  by decide +kernel

private def checkpoint3 : Point :=
  .affine 4834662127633465278110042732601531744021 5452647293773160095263954556158870877923

private theorem step3 :
  runChunk candidate curveA curveB basePoint checkpoint2 (32, 2067634546) = some checkpoint3 :=
  by decide +kernel

private def checkpoint4 : Point :=
  .infinity

private theorem step4 :
  runChunk candidate curveA curveB basePoint checkpoint3 (32, 2190007891) = some checkpoint4 :=
  by decide +kernel

private def trail : List TrailChunk :=
  [(32, 18826515, checkpoint1),
    (32, 2962151366, checkpoint2),
    (32, 2067634546, checkpoint3),
    (32, 2190007891, checkpoint4)]

private theorem validTrail : TrailValid candidate curveA curveB basePoint checkpoint0 trail :=
  ⟨step1, step2, step3, step4, rfl⟩

theorem XausaPrime.p8730277701873725920082722920153973788613 : Nat.Prime 8730277701873725920082722920153973788613 :=
  prime_of_verified_trail (a := curveA) (b := curveB) (x := baseX) (y := baseY)
    (u := 5666905452779979527271718311195648667242) (trail := trail)
    XausaPrime.p1491590244639283430741494848081682003 (by decide +kernel) (by decide +kernel) validTrail
