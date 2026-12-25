import Certified6Step001
import XausaChunks

open Hex.ECPP

private def candidate : Nat := 984668894784962329434160024271267878928869
private def curveA : Nat := 3391094784
private def curveB : Nat := 255075998398370304509925697153812218488135
private def baseX : Nat := 73278123450045734703559555351575679628650
private def baseY : Nat := 663036175138021591296258422130645768803991
private def basePoint : Point := .affine baseX baseY
private def checkpoint0 : Point := .infinity

private def checkpoint1 : Point :=
  .affine 651126646607131768448231876427928315366450 514814981259891103299088859858948733832208

private theorem step1 :
  runChunk candidate curveA curveB basePoint checkpoint0 (32, 212633180) = some checkpoint1 :=
  by decide +kernel

private def checkpoint2 : Point :=
  .affine 218442837303599695040443555906431839543786 772761083694204029843202427490278757644117

private theorem step2 :
  runChunk candidate curveA curveB basePoint checkpoint1 (32, 3325912702) = some checkpoint2 :=
  by decide +kernel

private def checkpoint3 : Point :=
  .infinity

private theorem step3 :
  runChunk candidate curveA curveB basePoint checkpoint2 (32, 1174085551) = some checkpoint3 :=
  by decide +kernel

private def trail : List TrailChunk :=
  [(32, 212633180, checkpoint1),
    (32, 3325912702, checkpoint2),
    (32, 1174085551, checkpoint3)]

private theorem validTrail : TrailValid candidate curveA curveB basePoint checkpoint0 trail :=
  ⟨step1, step2, step3, rfl⟩

theorem XausaPrime.p984668894784962329434160024271267878928869 : Nat.Prime 984668894784962329434160024271267878928869 :=
  prime_of_verified_trail (a := curveA) (b := curveB) (x := baseX) (y := baseY)
    (u := 812590881077169031357661569539266680529064) (trail := trail)
    XausaPrime.p3922389867323702642099298223 (by decide +kernel) (by decide +kernel) validTrail
