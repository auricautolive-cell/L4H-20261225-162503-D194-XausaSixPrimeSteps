import Certified5Step002
import XausaChunks

open Hex.ECPP

private def candidate : Nat := 21724626527364529901149740494783831993273179
private def curveA : Nat := 0
private def curveB : Nat := 18276329445533266140510609441792235477945064
private def baseX : Nat := 4812026979264175412807175767550894264826549
private def baseY : Nat := 3567443594415086320009180062135002087480829
private def basePoint : Point := .affine baseX baseY
private def checkpoint0 : Point := .infinity

private def checkpoint1 : Point :=
  .affine 5817742478250818790507570148699268667515353 9625116540949407641116902078869237007087099

private theorem step1 :
  runChunk candidate curveA curveB basePoint checkpoint0 (32, 52) = some checkpoint1 :=
  by decide +kernel

private def checkpoint2 : Point :=
  .affine 1447014765800244320564057130995755415900325 10787916817733706160633228890703961423526058

private theorem step2 :
  runChunk candidate curveA curveB basePoint checkpoint1 (32, 3692492605) = some checkpoint2 :=
  by decide +kernel

private def checkpoint3 : Point :=
  .affine 12326001701312812224517941951376227693372316 2616169646624172144780041575517599865871365

private theorem step3 :
  runChunk candidate curveA curveB basePoint checkpoint2 (32, 4110738700) = some checkpoint3 :=
  by decide +kernel

private def checkpoint4 : Point :=
  .infinity

private theorem step4 :
  runChunk candidate curveA curveB basePoint checkpoint3 (32, 2804536189) = some checkpoint4 :=
  by decide +kernel

private def trail : List TrailChunk :=
  [(32, 52, checkpoint1),
    (32, 3692492605, checkpoint2),
    (32, 4110738700, checkpoint3),
    (32, 2804536189, checkpoint4)]

private theorem validTrail : TrailValid candidate curveA curveB basePoint checkpoint0 trail :=
  ⟨step1, step2, step3, step4, rfl⟩

theorem XausaPrime.p21724626527364529901149740494783831993273179 : Nat.Prime 21724626527364529901149740494783831993273179 :=
  prime_of_verified_trail (a := curveA) (b := curveB) (x := baseX) (y := baseY)
    (u := 19455716874883556573110228808844220105913489) (trail := trail)
    XausaPrime.p4187978916837901137405937308541 (by decide +kernel) (by decide +kernel) validTrail
