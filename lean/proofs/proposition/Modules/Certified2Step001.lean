import PrimeLeaves
import XausaChunks

open Hex.ECPP

private def candidate : Nat := 212651045655942571686231283253965591
private def curveA : Nat := 0
private def curveB : Nat := 60001691335680921793461318350020189
private def baseX : Nat := 31007252390315671869721063986820730
private def baseY : Nat := 105900385955465647555197930591643646
private def basePoint : Point := .affine baseX baseY
private def checkpoint0 : Point := .infinity

private def checkpoint1 : Point :=
  .affine 31007252390315671869721063986820730 105900385955465647555197930591643646

private theorem step1 :
  runChunk candidate curveA curveB basePoint checkpoint0 (32, 1) = some checkpoint1 :=
  by decide +kernel

private def checkpoint2 : Point :=
  .affine 174483363838228906083661958922312224 173455562816312440175270844872201837

private theorem step2 :
  runChunk candidate curveA curveB basePoint checkpoint1 (32, 793558455) = some checkpoint2 :=
  by decide +kernel

private def checkpoint3 : Point :=
  .affine 72815132691364597054159276307500472 139270853870519749550177833350716640

private theorem step3 :
  runChunk candidate curveA curveB basePoint checkpoint2 (32, 3395750872) = some checkpoint3 :=
  by decide +kernel

private def checkpoint4 : Point :=
  .infinity

private theorem step4 :
  runChunk candidate curveA curveB basePoint checkpoint3 (32, 4100391965) = some checkpoint4 :=
  by decide +kernel

private def trail : List TrailChunk :=
  [(32, 1, checkpoint1),
    (32, 793558455, checkpoint2),
    (32, 3395750872, checkpoint3),
    (32, 4100391965, checkpoint4)]

private theorem validTrail : TrailValid candidate curveA curveB basePoint checkpoint0 trail :=
  ⟨step1, step2, step3, step4, rfl⟩

theorem XausaPrime.p212651045655942571686231283253965591 : Nat.Prime 212651045655942571686231283253965591 :=
  prime_of_verified_trail (a := curveA) (b := curveB) (x := baseX) (y := baseY)
    (u := 88876004137134842019275052277254188) (trail := trail)
    XausaPrime.p93866732255762334437383537693 (by decide +kernel) (by decide +kernel) validTrail
