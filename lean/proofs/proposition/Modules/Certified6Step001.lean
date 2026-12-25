import PrimeLeaves
import XausaChunks

open Hex.ECPP

private def candidate : Nat := 3922389867323702642099298223
private def curveA : Nat := 0
private def curveB : Nat := 3828626433518329771147801710
private def baseX : Nat := 1360428695767224385769523596
private def baseY : Nat := 1729501154115995499655870232
private def basePoint : Point := .affine baseX baseY
private def checkpoint0 : Point := .infinity

private def checkpoint1 : Point :=
  .affine 3271489358551345138695564221 106736474727162180732048630

private theorem step1 :
  runChunk candidate curveA curveB basePoint checkpoint0 (32, 211345050) = some checkpoint1 :=
  by decide +kernel

private def checkpoint2 : Point :=
  .infinity

private theorem step2 :
  runChunk candidate curveA curveB basePoint checkpoint1 (32, 2308261519) = some checkpoint2 :=
  by decide +kernel

private def trail : List TrailChunk :=
  [(32, 211345050, checkpoint1),
    (32, 2308261519, checkpoint2)]

private theorem validTrail : TrailValid candidate curveA curveB basePoint checkpoint0 trail :=
  ⟨step1, step2, rfl⟩

theorem XausaPrime.p3922389867323702642099298223 : Nat.Prime 3922389867323702642099298223 :=
  prime_of_verified_trail (a := curveA) (b := curveB) (x := baseX) (y := baseY)
    (u := 1465196732441760757344861684) (trail := trail)
    XausaPrime.p907720080229746319 (by decide +kernel) (by decide +kernel) validTrail
