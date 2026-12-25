import PrimeLeaves
import XausaChunks

open Hex.ECPP

private def candidate : Nat := 670493858845900975603
private def curveA : Nat := 0
private def curveB : Nat := 1703819870032015809
private def baseX : Nat := 160435047001610048678
private def baseY : Nat := 135783801595432037693
private def basePoint : Point := .affine baseX baseY
private def checkpoint0 : Point := .infinity

private def checkpoint1 : Point :=
  .affine 486117305343967427336 189484247076339839572

private theorem step1 :
  runChunk candidate curveA curveB basePoint checkpoint0 (32, 50113) = some checkpoint1 :=
  by decide +kernel

private def checkpoint2 : Point :=
  .infinity

private theorem step2 :
  runChunk candidate curveA curveB basePoint checkpoint1 (32, 4215029085) = some checkpoint2 :=
  by decide +kernel

private def trail : List TrailChunk :=
  [(32, 50113, checkpoint1),
    (32, 4215029085, checkpoint2)]

private theorem validTrail : TrailValid candidate curveA curveB basePoint checkpoint0 trail :=
  ⟨step1, step2, rfl⟩

theorem XausaPrime.p670493858845900975603 : Nat.Prime 670493858845900975603 :=
  prime_of_verified_trail (a := curveA) (b := curveB) (x := baseX) (y := baseY)
    (u := 214355936665676873697) (trail := trail)
    XausaPrime.p215237911133533 (by decide +kernel) (by decide +kernel) validTrail
