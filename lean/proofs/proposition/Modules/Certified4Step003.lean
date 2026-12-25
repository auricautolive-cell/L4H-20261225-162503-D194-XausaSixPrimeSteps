import Certified4Step002
import XausaChunks

open Hex.ECPP

private def candidate : Nat := 1491590244639283430741494848081682003
private def curveA : Nat := 0
private def curveB : Nat := 1
private def baseX : Nat := 53610632989954435787567471070301055
private def baseY : Nat := 210990221029498093294533586181077804
private def basePoint : Point := .affine baseX baseY
private def checkpoint0 : Point := .infinity

private def checkpoint1 : Point :=
  .affine 561382279872185740959882950002026014 787586454329142878091394051888647664

private theorem step1 :
  runChunk candidate curveA curveB basePoint checkpoint0 (32, 1554) = some checkpoint1 :=
  by decide +kernel

private def checkpoint2 : Point :=
  .affine 1288834930150195167893759764820247803 846144551158916380140727449826554373

private theorem step2 :
  runChunk candidate curveA curveB basePoint checkpoint1 (32, 3789733876) = some checkpoint2 :=
  by decide +kernel

private def checkpoint3 : Point :=
  .affine 694818767255549855053806997718956048 458449276772660187072632402659892169

private theorem step3 :
  runChunk candidate curveA curveB basePoint checkpoint2 (32, 1392819561) = some checkpoint3 :=
  by decide +kernel

private def checkpoint4 : Point :=
  .infinity

private theorem step4 :
  runChunk candidate curveA curveB basePoint checkpoint3 (32, 191172747) = some checkpoint4 :=
  by decide +kernel

private def trail : List TrailChunk :=
  [(32, 1554, checkpoint1),
    (32, 3789733876, checkpoint2),
    (32, 1392819561, checkpoint3),
    (32, 191172747, checkpoint4)]

private theorem validTrail : TrailValid candidate curveA curveB basePoint checkpoint0 trail :=
  ⟨step1, step2, step3, step4, rfl⟩

theorem XausaPrime.p1491590244639283430741494848081682003 : Nat.Prime 1491590244639283430741494848081682003 :=
  prime_of_verified_trail (a := curveA) (b := curveB) (x := baseX) (y := baseY)
    (u := 939149413291400678615015274718096076) (trail := trail)
    XausaPrime.p123190472798090802063575139815563 (by decide +kernel) (by decide +kernel) validTrail
