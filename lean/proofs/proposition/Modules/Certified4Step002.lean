import Certified4Step001
import XausaChunks

open Hex.ECPP

private def candidate : Nat := 123190472798090802063575139815563
private def curveA : Nat := 0
private def curveB : Nat := 18478632456832064005010675291826
private def baseX : Nat := 112821817809472292442574891440334
private def baseY : Nat := 33969282746517581470157051203355
private def basePoint : Point := .affine baseX baseY
private def checkpoint0 : Point := .infinity

private def checkpoint1 : Point :=
  .affine 39461627706480278348267767327063 15679746527269946285545526623344

private theorem step1 :
  runChunk candidate curveA curveB basePoint checkpoint0 (32, 151731) = some checkpoint1 :=
  by decide +kernel

private def checkpoint2 : Point :=
  .affine 25806519779874017079596219046546 44613309267847062919479452996632

private theorem step2 :
  runChunk candidate curveA curveB basePoint checkpoint1 (32, 2614744511) = some checkpoint2 :=
  by decide +kernel

private def checkpoint3 : Point :=
  .infinity

private theorem step3 :
  runChunk candidate curveA curveB basePoint checkpoint2 (32, 2171775869) = some checkpoint3 :=
  by decide +kernel

private def trail : List TrailChunk :=
  [(32, 151731, checkpoint1),
    (32, 2614744511, checkpoint2),
    (32, 2171775869, checkpoint3)]

private theorem validTrail : TrailValid candidate curveA curveB basePoint checkpoint0 trail :=
  ⟨step1, step2, step3, rfl⟩

theorem XausaPrime.p123190472798090802063575139815563 : Nat.Prime 123190472798090802063575139815563 :=
  prime_of_verified_trail (a := curveA) (b := curveB) (x := baseX) (y := baseY)
    (u := 100247498016420306486950564451988) (trail := trail)
    XausaPrime.p2798954155290188288535421 (by decide +kernel) (by decide +kernel) validTrail
