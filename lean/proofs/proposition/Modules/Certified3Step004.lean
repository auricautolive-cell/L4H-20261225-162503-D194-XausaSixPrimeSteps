import Certified3Step003
import XausaChunks

open Hex.ECPP

private def candidate : Nat := 207866955915270918843237914680527956319766531
private def curveA : Nat := 207866955915270918843237914680527956169238531
private def curveB : Nat := 629407744000
private def baseX : Nat := 36829718780258604903614650032594841655988526
private def baseY : Nat := 167870825866554133120355778519229310604411322
private def basePoint : Point := .affine baseX baseY
private def checkpoint0 : Point := .infinity

private def checkpoint1 : Point :=
  .affine 123939855145871606724870204488156025565996865 21590479230376230497524322236034702265035966

private theorem step1 :
  runChunk candidate curveA curveB basePoint checkpoint0 (32, 302) = some checkpoint1 :=
  by decide +kernel

private def checkpoint2 : Point :=
  .affine 167459482340360879030019002764539505784933905 77768897721791787617490972446470296159669733

private theorem step2 :
  runChunk candidate curveA curveB basePoint checkpoint1 (32, 3043682426) = some checkpoint2 :=
  by decide +kernel

private def checkpoint3 : Point :=
  .affine 31285847431446331398584612679545568541414795 112221010460458905354329211315618217273458227

private theorem step3 :
  runChunk candidate curveA curveB basePoint checkpoint2 (32, 2095009998) = some checkpoint3 :=
  by decide +kernel

private def checkpoint4 : Point :=
  .affine 178502414186797056299314612013333834945777534 24787624309992185319262435933157221437473545

private theorem step4 :
  runChunk candidate curveA curveB basePoint checkpoint3 (32, 3083835147) = some checkpoint4 :=
  by decide +kernel

private def checkpoint5 : Point :=
  .infinity

private theorem step5 :
  runChunk candidate curveA curveB basePoint checkpoint4 (32, 2552944273) = some checkpoint5 :=
  by decide +kernel

private def trail : List TrailChunk :=
  [(32, 302, checkpoint1),
    (32, 3043682426, checkpoint2),
    (32, 2095009998, checkpoint3),
    (32, 3083835147, checkpoint4),
    (32, 2552944273, checkpoint5)]

private theorem validTrail : TrailValid candidate curveA curveB basePoint checkpoint0 trail :=
  ⟨step1, step2, step3, step4, step5, rfl⟩

theorem XausaPrime.p207866955915270918843237914680527956319766531 : Nat.Prime 207866955915270918843237914680527956319766531 :=
  prime_of_verified_trail (a := curveA) (b := curveB) (x := baseX) (y := baseY)
    (u := 89672132764477646609091727270586281735043437) (trail := trail)
    XausaPrime.p103006420176051000417869346027779090208401 (by decide +kernel) (by decide +kernel) validTrail
