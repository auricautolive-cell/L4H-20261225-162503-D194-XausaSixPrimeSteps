import Certified5Step001
import XausaChunks

open Hex.ECPP

private def candidate : Nat := 4187978916837901137405937308541
private def curveA : Nat := 0
private def curveB : Nat := 388252859427564982552907012865
private def baseX : Nat := 81475829709901230243701993680
private def baseY : Nat := 3661437503459874024781318477849
private def basePoint : Point := .affine baseX baseY
private def checkpoint0 : Point := .infinity

private def checkpoint1 : Point :=
  .affine 2191494378309974829863765651571 3750837084227961865153117150896

private theorem step1 :
  runChunk candidate curveA curveB basePoint checkpoint0 (32, 312) = some checkpoint1 :=
  by decide +kernel

private def checkpoint2 : Point :=
  .affine 717432478218665126421554347305 4211941963836096140112944303

private theorem step2 :
  runChunk candidate curveA curveB basePoint checkpoint1 (32, 785451414) = some checkpoint2 :=
  by decide +kernel

private def checkpoint3 : Point :=
  .infinity

private theorem step3 :
  runChunk candidate curveA curveB basePoint checkpoint2 (32, 3451065085) = some checkpoint3 :=
  by decide +kernel

private def trail : List TrailChunk :=
  [(32, 312, checkpoint1),
    (32, 785451414, checkpoint2),
    (32, 3451065085, checkpoint3)]

private theorem validTrail : TrailValid candidate curveA curveB basePoint checkpoint0 trail :=
  ⟨step1, step2, step3, rfl⟩

theorem XausaPrime.p4187978916837901137405937308541 : Nat.Prime 4187978916837901137405937308541 :=
  prime_of_verified_trail (a := curveA) (b := curveB) (x := baseX) (y := baseY)
    (u := 3380000673159387977614158518648) (trail := trail)
    XausaPrime.p5758757639136558125821 (by decide +kernel) (by decide +kernel) validTrail
