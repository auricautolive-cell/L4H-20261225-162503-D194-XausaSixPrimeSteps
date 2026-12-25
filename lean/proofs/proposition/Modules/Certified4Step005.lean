import Certified4Step004
import XausaChunks

open Hex.ECPP

private def candidate : Nat := 3331473971035013811103480235170004247930737353
private def curveA : Nat := 1
private def curveB : Nat := 0
private def baseX : Nat := 2793613406921685256737319825147733159481193456
private def baseY : Nat := 2034270067370466711031983669956610772039842725
private def basePoint : Point := .affine baseX baseY
private def checkpoint0 : Point := .infinity

private def checkpoint1 : Point :=
  .affine 1363117837371713334721087810852051938679998564 135220634048775322769782807593440173876567597

private theorem step1 :
  runChunk candidate curveA curveB basePoint checkpoint0 (32, 25) = some checkpoint1 :=
  by decide +kernel

private def checkpoint2 : Point :=
  .affine 2777711897176581279868852011500226833908296921 675098968828731550095908874423459097592358003

private theorem step2 :
  runChunk candidate curveA curveB basePoint checkpoint1 (32, 2817413931) = some checkpoint2 :=
  by decide +kernel

private def checkpoint3 : Point :=
  .affine 2789998827052699951494563766392122151546053052 977945085208201572184489935124046244489980206

private theorem step3 :
  runChunk candidate curveA curveB basePoint checkpoint2 (32, 2983941357) = some checkpoint3 :=
  by decide +kernel

private def checkpoint4 : Point :=
  .affine 1625171440936204921700230751141183683201129441 260414525162895029791338500783613018800626853

private theorem step4 :
  runChunk candidate curveA curveB basePoint checkpoint3 (32, 531646783) = some checkpoint4 :=
  by decide +kernel

private def checkpoint5 : Point :=
  .infinity

private theorem step5 :
  runChunk candidate curveA curveB basePoint checkpoint4 (32, 3432779717) = some checkpoint5 :=
  by decide +kernel

private def trail : List TrailChunk :=
  [(32, 25, checkpoint1),
    (32, 2817413931, checkpoint2),
    (32, 2983941357, checkpoint3),
    (32, 531646783, checkpoint4),
    (32, 3432779717, checkpoint5)]

private theorem validTrail : TrailValid candidate curveA curveB basePoint checkpoint0 trail :=
  ⟨step1, step2, step3, step4, step5, rfl⟩

theorem XausaPrime.p3331473971035013811103480235170004247930737353 : Nat.Prime 3331473971035013811103480235170004247930737353 :=
  prime_of_verified_trail (a := curveA) (b := curveB) (x := baseX) (y := baseY)
    (u := 2498605478276260358327610176377503185948053015) (trail := trail)
    XausaPrime.p8730277701873725920082722920153973788613 (by decide +kernel) (by decide +kernel) validTrail
