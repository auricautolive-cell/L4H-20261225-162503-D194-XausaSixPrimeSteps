import PrimeLeaves
import XausaChunks

open Hex.ECPP

private def candidate : Nat := 5758757639136558125821
private def curveA : Nat := 0
private def curveB : Nat := 2677083327572400142825
private def baseX : Nat := 1166478771592561035039
private def baseY : Nat := 3030914304949991669414
private def basePoint : Point := .affine baseX baseY
private def checkpoint0 : Point := .infinity

private def checkpoint1 : Point :=
  .affine 5752194659671084076753 3473915041367997751651

private theorem step1 :
  runChunk candidate curveA curveB basePoint checkpoint0 (32, 203) = some checkpoint1 :=
  by decide +kernel

private def checkpoint2 : Point :=
  .infinity

private theorem step2 :
  runChunk candidate curveA curveB basePoint checkpoint1 (32, 286292795) = some checkpoint2 :=
  by decide +kernel

private def trail : List TrailChunk :=
  [(32, 203, checkpoint1),
    (32, 286292795, checkpoint2)]

private theorem validTrail : TrailValid candidate curveA curveB basePoint checkpoint0 trail :=
  ⟨step1, step2, rfl⟩

theorem XausaPrime.p5758757639136558125821 : Nat.Prime 5758757639136558125821 :=
  prime_of_verified_trail (a := curveA) (b := curveB) (x := baseX) (y := baseY)
    (u := 3787103006564319672617) (trail := trail)
    XausaPrime.p872164653883 (by decide +kernel) (by decide +kernel) validTrail
