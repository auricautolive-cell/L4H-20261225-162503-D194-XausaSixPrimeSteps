import Certified3Step001
import XausaChunks

open Hex.ECPP

private def candidate : Nat := 208274250506414573296295623289557
private def curveA : Nat := 0
private def curveB : Nat := 60478613146774533330021676344822
private def baseX : Nat := 12828443085408907113857124414988
private def baseY : Nat := 24390018986925302085128350134977
private def basePoint : Point := .affine baseX baseY
private def checkpoint0 : Point := .infinity

private def checkpoint1 : Point :=
  .affine 170693952322386395242291580464826 28008727340543173527880769860847

private theorem step1 :
  runChunk candidate curveA curveB basePoint checkpoint0 (32, 36) = some checkpoint1 :=
  by decide +kernel

private def checkpoint2 : Point :=
  .affine 108897927477868865980512764048830 59949209740057786577329132437241

private theorem step2 :
  runChunk candidate curveA curveB basePoint checkpoint1 (32, 1492694065) = some checkpoint2 :=
  by decide +kernel

private def checkpoint3 : Point :=
  .infinity

private theorem step3 :
  runChunk candidate curveA curveB basePoint checkpoint2 (32, 248819187) = some checkpoint3 :=
  by decide +kernel

private def trail : List TrailChunk :=
  [(32, 36, checkpoint1),
    (32, 1492694065, checkpoint2),
    (32, 248819187, checkpoint3)]

private theorem validTrail : TrailValid candidate curveA curveB basePoint checkpoint0 trail :=
  ⟨step1, step2, step3, rfl⟩

theorem XausaPrime.p208274250506414573296295623289557 : Nat.Prime 208274250506414573296295623289557 :=
  prime_of_verified_trail (a := curveA) (b := curveB) (x := baseX) (y := baseY)
    (u := 196570776977715694967294121029905) (trail := trail)
    XausaPrime.p670493858845900975603 (by decide +kernel) (by decide +kernel) validTrail
