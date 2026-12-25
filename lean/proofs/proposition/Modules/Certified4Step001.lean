import PrimeLeaves
import XausaChunks

open Hex.ECPP

private def candidate : Nat := 2798954155290188288535421
private def curveA : Nat := 0
private def curveB : Nat := 1136889959608814430962489
private def baseX : Nat := 916825427923727144610425
private def baseY : Nat := 1935474402846408954756500
private def basePoint : Point := .affine baseX baseY
private def checkpoint0 : Point := .infinity

private def checkpoint1 : Point :=
  .affine 521640006789351256065395 2178942903057037349357850

private theorem step1 :
  runChunk candidate curveA curveB basePoint checkpoint0 (32, 8087) = some checkpoint1 :=
  by decide +kernel

private def checkpoint2 : Point :=
  .infinity

private theorem step2 :
  runChunk candidate curveA curveB basePoint checkpoint1 (32, 1080461687) = some checkpoint2 :=
  by decide +kernel

private def trail : List TrailChunk :=
  [(32, 8087, checkpoint1),
    (32, 1080461687, checkpoint2)]

private theorem validTrail : TrailValid candidate curveA curveB basePoint checkpoint0 trail :=
  ⟨step1, step2, rfl⟩

theorem XausaPrime.p2798954155290188288535421 : Nat.Prime 2798954155290188288535421 :=
  prime_of_verified_trail (a := curveA) (b := curveB) (x := baseX) (y := baseY)
    (u := 416687239300533106647511) (trail := trail)
    XausaPrime.p34734480984439 (by decide +kernel) (by decide +kernel) validTrail
