import Certified6Step002
import XausaChunks

open Hex.ECPP

private def candidate : Nat := 21531352753833859876919919571943942373507299405775823
private def curveA : Nat := 0
private def curveB : Nat := 20055548444052360292612316691433165969923698135710783
private def baseX : Nat := 4555098362702669659213154244171993024919673609075817
private def baseY : Nat := 3425317574316065505971205265192849924015385551745367
private def basePoint : Point := .affine baseX baseY
private def checkpoint0 : Point := .infinity

private def checkpoint1 : Point :=
  .affine 21235232441676489924976113345054938056541955974602174 4615366762689790546460263278924544124632035372123860

private theorem step1 :
  runChunk candidate curveA curveB basePoint checkpoint0 (32, 2893) = some checkpoint1 :=
  by decide +kernel

private def checkpoint2 : Point :=
  .affine 7261884401247105219794233292742891054505619041161705 2032930561306842069197091990258849568479821404715713

private theorem step2 :
  runChunk candidate curveA curveB basePoint checkpoint1 (32, 2928343600) = some checkpoint2 :=
  by decide +kernel

private def checkpoint3 : Point :=
  .affine 18055322771670370071148382761910143742372068205723102 8585706557496962407088684975256122900197054613908702

private theorem step3 :
  runChunk candidate curveA curveB basePoint checkpoint2 (32, 2653517212) = some checkpoint3 :=
  by decide +kernel

private def checkpoint4 : Point :=
  .affine 16063871362518286277857612547112011514202203826179442 8317450456713036963781817272304172947789066747500249

private theorem step4 :
  runChunk candidate curveA curveB basePoint checkpoint3 (32, 2804177574) = some checkpoint4 :=
  by decide +kernel

private def checkpoint5 : Point :=
  .infinity

private theorem step5 :
  runChunk candidate curveA curveB basePoint checkpoint4 (32, 2934702565) = some checkpoint5 :=
  by decide +kernel

private def trail : List TrailChunk :=
  [(32, 2893, checkpoint1),
    (32, 2928343600, checkpoint2),
    (32, 2653517212, checkpoint3),
    (32, 2804177574, checkpoint4),
    (32, 2934702565, checkpoint5)]

private theorem validTrail : TrailValid candidate curveA curveB basePoint checkpoint0 trail :=
  ⟨step1, step2, step3, step4, step5, rfl⟩

theorem XausaPrime.p21531352753833859876919919571943942373507299405775823 : Nat.Prime 21531352753833859876919919571943942373507299405775823 :=
  prime_of_verified_trail (a := curveA) (b := curveB) (x := baseX) (y := baseY)
    (u := 9189511787159594490521339332967845236724398282674439) (trail := trail)
    XausaPrime.p984668894784962329434160024271267878928869 (by decide +kernel) (by decide +kernel) validTrail
